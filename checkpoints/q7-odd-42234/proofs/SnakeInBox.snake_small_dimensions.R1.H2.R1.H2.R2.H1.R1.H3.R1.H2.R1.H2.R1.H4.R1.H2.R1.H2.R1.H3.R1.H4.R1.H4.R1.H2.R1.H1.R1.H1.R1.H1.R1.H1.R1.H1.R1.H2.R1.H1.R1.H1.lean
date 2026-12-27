import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2466332 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 132507192107217) (lf 286725) (lf 286725)) (node (lf 125906229436579) (lf 3539315) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705591) (lf 123709622395033)) (node (node (lf 1695903) (lf 1720444884026638398) (lf 1695903) (lf 1695903)) (node (lf 12550774955) (lf 14227767303) (lf 12550774955) (lf 12550774955)) (lf 55530505150531) (lf 9298167940976408625308)) (node (node (lf 13745439023113) (lf 3473689) (lf 13745439023113) (lf 13745439023113)) (node (lf 7084346957107568115856) (lf 116559507521576) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 50032947060803) (lf 13134550210374361710628)) (node (node (lf 2214846491) (lf 3211591) (lf 2214846491) (lf 2214846491)) (node (lf 106115288703145) (lf 126457259802696) (lf 106115288703145) (lf 106115288703145)) (lf 62128917192781) (lf 16040681643))) (node (node (node (lf 873787397950718084) (lf 8892402629997261095088) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540137507) (lf 3473791) (lf 56628540137507) (lf 56628540137507)) (lf 140200551866543) (lf 12765570287405265141786)) (node (node (lf 1812127763) (lf 141304224686273) (lf 1812127763) (lf 1812127763)) (node (lf 11879686315) (lf 17046757502) (lf 11879686315) (lf 11879686315)) (lf 125907840344261) (lf 140202699612367)) (node (node (lf 101715631349897) (lf 3227941) (lf 101715631349897) (lf 101715631349897)) (node (lf 33538661834773) (lf 119858847760436) (lf 33538661834773) (lf 33538661834773)) (lf 5167996997) (lf 13208364209916567371814)) (node (node (lf 14966579355) (lf 3162451) (lf 14966579355) (lf 14966579355)) (node (lf 33539064487963) (lf 15302574180) (lf 33539064487963) (lf 33539064487963)) (lf 8855446076609906966672) (lf 16175177957))) (node (node (node (lf 1630343) (lf 1892535) (lf 1630343) (lf 1630343)) (node (lf 57727112241189) (lf 14227767301) (lf 57727112241189) (lf 57727112241189)) (lf 106115691323553) (lf 51133398294557)) (node (node (lf 46732801187861) (lf 3326211) (lf 46732801187861) (lf 46732801187861)) (node (lf 3154468903) (lf 15033171985) (lf 3154468903) (lf 3154468903)) (lf 118211393167559) (lf 141302345490649)) (node (node (lf 120407060603027) (lf 3211569) (lf 120407060603027) (lf 120407060603027)) (node (lf 103366241058964) (lf 126456051843126) (lf 103366241058964) (lf 103366241058964)) (lf 15906480325) (lf 57731273269289)) (node (node (lf 123705863938201) (lf 3408225) (lf 123705863938201) (lf 123705863938201)) (node (lf 33539064504365) (lf 16644833376) (lf 33539064504365) (lf 33539064504365)) (lf 121510599237829) (lf 9298240007367613317292))) (node (node (node (lf 253969) (lf 208915598770236) (lf 253969) (lf 253969)) (node (lf 101716705222793) (lf 16912523388) (lf 101716705222793) (lf 101716705222793)) (lf 1597507) (lf 139103053766869)) (node (node (lf 7822230220957683957892) (lf 3326221) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8781505959783715651750) (lf 12886147096) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128106595147973) (lf 9445746396616225063072)) (node (node (lf 6241394717) (lf 3391803) (lf 6241394717) (lf 6241394717)) (node (lf 12819292311) (lf 139650460008506) (lf 12819292311) (lf 12819292311)) (lf 14027448519) (lf 132506789388457)) (node (node (lf 93469629776035) (lf 3506535) (lf 93469629776035) (lf 93469629776035)) (node (lf 139100906021037) (lf 17047683198) (lf 139100906021037) (lf 139100906021037)) (lf 123709622509781) (lf 16040911023)))) (node (node (node (node (lf 548883) (lf 132507192074417) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 3219847) (lf 125906229502117) (lf 125906229502117)) (lf 69823216672799) (lf 9150593986187843240088)) (node (node (lf 270353) (lf 141304358756543) (lf 270353) (lf 270353)) (node (lf 12550758563) (lf 15033171975) (lf 12550758563) (lf 12550758563)) (lf 55531042054213) (lf 69825498701855)) (node (node (lf 31338296188949) (lf 3195163) (lf 31338296188949) (lf 31338296188949)) (node (lf 3691421747) (lf 125355600674856) (lf 3691421747) (lf 3691421747)) (lf 120410416455883) (lf 130307766132901)) (node (node (lf 2080595991) (lf 3408201) (lf 2080595991) (lf 2080595991)) (node (lf 136901614280873) (lf 139651399532616) (lf 136901614280873) (lf 136901614280873)) (lf 101553901350691461298487312) (lf 15839346858))) (node (node (node (lf 565253) (lf 811091) (lf 565253) (lf 565253)) (node (lf 100616656707747) (lf 1089543) (lf 100616656707747) (lf 100616656707747)) (lf 7084410014100092207262) (lf 122610245001371)) (node (node (lf 10134659219) (lf 141303956119745) (lf 10134659219) (lf 10134659219)) (node (lf 11879686309) (lf 12214255633) (lf 11879686309) (lf 11879686309)) (lf 8412634141899923931268) (lf 9371950412022486253726)) (node (node (lf 7969822186296669536392) (lf 3375401) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339638464533) (lf 131953475846196) (lf 31339638464533) (lf 31339638464533)) (lf 7315529805) (lf 16040927463)) (node (node (lf 8191210140627843104918) (lf 3424597) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11584825526706189451290) (lf 16913186940) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 5704933395) (lf 16980484325))) (node (node (node (lf 79791760605864921497911300) (lf 17249018073) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89464347826477860678582308) (lf 14630469637) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 141300197728441) (lf 68725987057749)) (node (node (lf 99516071190675) (lf 3482023) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 15435874321) (lf 7449468967) (lf 7449468967)) (lf 8486430125394151096454) (lf 141302345490593)) (node (node (lf 120409073901723) (lf 3424565) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638441930775) (lf 139650191573046) (lf 34638441930775) (lf 34638441930775)) (lf 5436465227) (lf 62129453998121)) (node (node (lf 8264866511433774596240) (lf 3514795) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723570860061) (lf 131956697071716) (lf 68723570860061) (lf 68723570860061)) (lf 120960776315076) (lf 62129856897071))) (node (node (node (lf 385031) (lf 141304224522429) (lf 385031) (lf 385031)) (node (lf 8560081976655523119240) (lf 1187975) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5570617411) (lf 123709890928845)) (node (node (lf 10256524826167014998022) (lf 3260687) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11215841098488869093392) (lf 119856968712216) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 128107668906181) (lf 6913024067)) (node (node (lf 10805813403) (lf 3178813) (lf 10805813403) (lf 10805813403)) (node (lf 31339772813353) (lf 14631305306) (lf 31339772813353) (lf 31339772813353)) (lf 14966972619) (lf 136905372803273)) (node (node (lf 55528894275619) (lf 3285391) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472885) (lf 123709622509769) (lf 1974385)))) (node (node (node (node (lf 1335429) (lf 132507057856721) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 3441021) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691405487) (lf 1794139)) (node (node (lf 1319057) (lf 1153061708313116862) (lf 1319057) (lf 1319057)) (node (lf 4094009387) (lf 15436144742) (lf 4094009387) (lf 4094009387)) (lf 97926681115943859833552900) (lf 123710025195735)) (node (node (lf 88520954929301) (lf 3211553) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959873587) (lf 138549740404776) (lf 3959873587) (lf 3959873587)) (lf 14698520779) (lf 129757943210148)) (node (node (lf 6375596055) (lf 3162443) (lf 6375596055) (lf 6375596055)) (node (lf 136902151184537) (lf 125358553464916) (lf 136902151184537) (lf 136902151184537)) (lf 132505178595529) (lf 62129722662989))) (node (node (node (lf 1613957) (lf 2089209) (lf 1613957) (lf 1613957)) (node (lf 127005338427555) (lf 12080685108) (lf 127005338427555) (lf 127005338427555)) (lf 9371810785588483047582) (lf 120960977551514)) (node (node (lf 1220629) (lf 9482770506747171569856) (lf 1220629) (lf 1220629)) (node (lf 15906218149) (lf 1572881) (lf 15906218149) (lf 15906218149)) (lf 1630279) (lf 53332555735073)) (node (node (lf 50031738724379) (lf 3506473) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464594523139899412) (lf 102266795671606) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027432139) (lf 15503777959)) (node (node (lf 53328528777241) (lf 3359067) (lf 53328528777241) (lf 53328528777241)) (node (lf 103916399583387) (lf 126458467762266) (lf 103916399583387) (lf 103916399583387)) (lf 1744981) (lf 16980484269))) (node (node (node (lf 7379454313395251101828) (lf 16711884985) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89464347826477860678565896) (lf 15301640197) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115288670369) (lf 68725718556749)) (node (node (lf 117110136283283) (lf 3178761) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819243183) (lf 2031761) (lf 12819243183) (lf 12819243183)) (lf 1646665) (lf 141302345441489)) (node (node (lf 981886983952629915) (lf 3359031) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11437233557518980268054) (lf 14362820666) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5302214727) (lf 128108608659625)) (node (node (lf 2885984291) (lf 3424613) (lf 2885984291) (lf 2885984291)) (node (lf 11658900734477227884572) (lf 131956831289446) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 120960574849172) (lf 69826438291503))) (node (node (node (lf 647215) (lf 140754468700348) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 12080701492) (lf 1400875) (lf 1400875)) (lf 13624713411) (lf 139103322218653)) (node (node (lf 100615985504407) (lf 3178773) (lf 100615985504407) (lf 100615985504407)) (node (lf 106114751783085) (lf 16644243480) (lf 106114751783085) (lf 106114751783085)) (lf 128107132035209) (lf 59930162520133)) (node (node (lf 10805813397) (lf 3350935) (lf 10805813397) (lf 10805813397)) (node (lf 1405154423310975000) (lf 16107700336) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 16040845519) (lf 9150666052579048063176)) (node (node (lf 55528894341157) (lf 3457393) (lf 55528894341157) (lf 55528894341157)) (lf 139100905971869) (lf 119311441666201) (lf 62129722695761)))) (node (node (node (node (lf 1597575) (lf 141303419314353) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 3359103) (lf 30239724216359) (lf 30239724216359)) (lf 106115691372703) (lf 12765570287955625001034)) (node (node (lf 1543675923) (lf 141304224751857) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 2031751) (lf 7315267629) (lf 7315267629)) (lf 117111747289283) (lf 123710025162959)) (node (node (lf 101715631349909) (lf 3391779) (lf 101715631349909) (lf 101715631349909)) (node (lf 1482805) (lf 12886376500) (lf 1482805) (lf 1482805)) (lf 14698504387) (lf 1892455)) (node (node (lf 12819112095) (lf 3178833) (lf 12819112095) (lf 12819112095)) (node (lf 9150418326558640242840) (lf 138552693194836) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 132506252353741) (lf 68726792429645))) (node (node (node (lf 581639) (lf 2089191) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 12483338298) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197744829) (lf 53332555817037)) (node (node (lf 46732801122323) (lf 3195139) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719403) (lf 1753105) (lf 3288719403) (lf 3288719403)) (lf 12027736546106338197510) (lf 1585320401457250336)) (node (node (lf 10404368998033204142098) (lf 3244331) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103915996881045) (lf 14362787894) (lf 103915996881045) (lf 103915996881045)) (lf 14027432133) (lf 57731273498697)) (node (node (lf 106113677910169) (lf 3277149) (lf 106113677910169) (lf 106113677910169)) (node (lf 855787295844155546) (lf 139652607492186) (lf 855787295844155546) (lf 855787295844155546)) (lf 1531274456545771540) (lf 139104396091597))) (node (node (node (lf 1417373) (lf 1153058409375531192) (lf 1417373) (lf 1417373)) (node (lf 128104984289447) (lf 16107044869) (lf 128104984289447) (lf 128104984289447)) (lf 9445602264933595545760) (lf 123709890977997)) (node (node (lf 117110136348821) (lf 3195149) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 92369177608216) (lf 16040452267) (lf 16040452267)) (lf 12101532526851584983048) (lf 8302034753247350751392)) (node (node (lf 4093878299) (lf 3506487) (lf 4093878299) (lf 4093878299)) (node (lf 101717107859607) (lf 126456320278586) (lf 101717107859607) (lf 101717107859607)) (lf 7449731143) (lf 136904835915977)) (node (node (lf 87650737709102135901454371) (lf 3359079) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 139101174472891) (lf 16644964464) (lf 139101174472891) (lf 139101174472891)) (lf 122609976533143) (lf 16175194287))) (node (node (node (lf 1302663) (lf 69826438225983) (lf 1302663) (lf 1302663)) (node (lf 96218878664867) (lf 12483354682) (lf 96218878664867) (lf 96218878664867)) (lf 42336097181763) (lf 8265136760400524181660)) (node (node (lf 6715326495144419672198) (lf 3227927) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106114751766697) (lf 100066832859176) (lf 106114751766697) (lf 106114751766697)) (lf 8560262138234951729288) (lf 57731139018789)) (node (node (lf 14832345237) (lf 3195205) (lf 14832345237) (lf 14832345237)) (node (lf 106115288719513) (lf 14362935368) (lf 106115288719513) (lf 106115288719513)) (lf 62127843434569) (lf 9150666052578913616040)) (node (node (lf 99517145063587) (lf 3391859) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808194401632412) (lf 136903762026697) (lf 13577312605488242360368))))) (node (node (node (node (node (lf 155655) (lf 132507192107185) (lf 155655) (lf 155655)) (node (lf 99517413531813) (lf 3252619) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705583) (lf 136904298930329)) (node (node (lf 1695919) (lf 1720444884026638398) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 1753095) (lf 102816082649251) (lf 102816082649251)) (lf 55531042021443) (lf 1826911)) (node (node (lf 31337759301653) (lf 3490073) (lf 31337759301653) (lf 31337759301653)) (node (lf 8855234388183685070992) (lf 14362673192) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1486230763086635074) (lf 13134568224772871192612)) (node (node (lf 2214846487) (lf 3227975) (lf 2214846487) (lf 2214846487)) (node (lf 106115288703129) (lf 131954818023496) (lf 106115288703129) (lf 106115288703129)) (lf 62128917192777) (lf 15973843146))) (node (node (node (lf 73733) (lf 9445818464107209818288) (lf 73733) (lf 73733)) (node (lf 56628540203047) (lf 3506559) (lf 56628540203047) (lf 56628540203047)) (lf 140200551866527) (lf 122610379350219)) (node (node (lf 3422773267) (lf 141304224555201) (lf 3422773267) (lf 3422773267)) (node (lf 11611234469) (lf 11274616849) (lf 11611234469) (lf 11611234469)) (lf 125908377215173) (lf 140202699612319)) (node (node (lf 6789122479188201341064) (lf 3309861) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 29140480991253) (lf 123157382692916) (lf 29140480991253) (lf 29140480991253)) (lf 7315497035) (lf 13208337187768711561254)) (node (node (lf 12819095703) (lf 3277139) (lf 12819095703) (lf 12819095703)) (node (lf 11584834534455804051498) (lf 15436791910) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 8855446076609772716176) (lf 16980517101))) (node (node (node (lf 40134926082057) (lf 1761463) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061861) (lf 14228168788) (lf 31339370061861) (lf 31339370061861)) (lf 141300197744801) (lf 68725718605901)) (node (node (lf 83417800140907063963435012) (lf 3350935) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243499) (lf 15033573472) (lf 4228243499) (lf 4228243499)) (lf 127007486189767) (lf 123710025179297)) (node (node (lf 120409073885339) (lf 3309873) (lf 120409073885339) (lf 120409073885339)) (node (lf 846777897163456660) (lf 131953610063926) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906611405) (lf 62129454227529)) (node (node (lf 123708011454621) (lf 3440993) (lf 123708011454621) (lf 123708011454621)) (node (lf 33539064504349) (lf 138553498501216) (lf 33539064504349) (lf 33539064504349)) (lf 121510599237781) (lf 1957999))) (node (node (node (lf 385041) (lf 208915598639164) (lf 385041) (lf 385041)) (node (lf 128105521225897) (lf 17046683653) (lf 128105521225897) (lf 128105521225897)) (lf 4765294659) (lf 121510733455517)) (node (node (lf 1237015) (lf 3162383) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 109961363914776) (lf 1450033) (lf 1450033)) (lf 119311039013063) (lf 6913040483)) (node (node (lf 4093878293) (lf 3440955) (lf 4093878293) (lf 4093878293)) (node (lf 12282290327) (lf 13423345736) (lf 12282290327) (lf 12282290327)) (lf 14966989007) (lf 136904835899593)) (node (node (lf 1351717) (lf 3539303) (lf 1351717) (lf 1351717)) (node (lf 139100906021021) (lf 139654889193596) (lf 139100906021021) (lf 139100906021021)) (lf 119311441764553) (lf 17114718415)))) (node (node (node (node (lf 548899) (lf 141303419363537) (lf 548899) (lf 548899)) (node (lf 6641602578041397330052) (lf 3375485) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11732412989545260630046) (lf 9150562459341049888920)) (node (node (lf 401425) (lf 17114718399) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 15301640199) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042086981) (lf 69825364451407)) (node (node (lf 84626873552489231146975240) (lf 3244315) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3959857203) (lf 126455112319016) (lf 3959857203) (lf 3959857203)) (lf 13893214411) (lf 128108474179749)) (node (node (lf 4228112411) (lf 3424585) (lf 4228112411) (lf 4228112411)) (node (lf 136901614280857) (lf 14363033684) (lf 136901614280857) (lf 136901614280857)) (lf 114912858317001) (lf 15973564586))) (node (node (node (lf 1122437) (lf 811059) (lf 1122437) (lf 1122437)) (node (lf 127004935774371) (lf 1089553) (lf 127004935774371) (lf 127004935774371)) (lf 9371810785588751548590) (lf 122060556427466)) (node (node (lf 10403094675) (lf 141303419248833) (lf 10403094675) (lf 10403094675)) (node (lf 12685025453) (lf 12215001142) (lf 12685025453) (lf 12685025453)) (lf 8412670170696942895236) (lf 1843297)) (node (node (lf 7969822190145161576584) (lf 3408169) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11363464596172608782372) (lf 16644472884) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6241755205) (lf 16040911047)) (node (node (lf 1318945) (lf 3473749) (lf 1318945) (lf 1318945)) (node (lf 11584834533905444192282) (lf 17047404670) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 6107586627) (lf 15906676941))) (node (node (node (lf 110512261243017) (lf 17249018041) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347790445215167578120) (lf 14630821978) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115557105825) (lf 53332555767837)) (node (node (lf 117108257235091) (lf 3514795) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449600047) (lf 15436226662) (lf 7449600047) (lf 7449600047)) (lf 8486466154191170060422) (lf 141302345474265)) (node (node (lf 120409073868947) (lf 3473717) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638307680295) (lf 12886425658) (lf 34638307680295) (lf 34638307680295)) (lf 5436465223) (lf 132506789404901)) (node (node (lf 8265006124671624773776) (lf 3162467) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 68723570810925) (lf 16644866148) (lf 68723570810925) (lf 68723570810925)) (lf 990910679573102740) (lf 69826572574799))) (node (node (node (lf 647175) (lf 139104127525053) (lf 647175) (lf 647175)) (node (lf 8560118005452542083208) (lf 10200743943) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6644392003) (lf 139103322218709)) (node (node (lf 87421443301523) (lf 3293455) (lf 87421443301523) (lf 87421443301523)) (node (lf 11216124826914795126800) (lf 125354526933016) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 128106595131529) (lf 6913024035)) (node (node (lf 10537361557) (lf 3277117) (lf 10537361557) (lf 10537361557)) (node (lf 31339772813337) (lf 15033958496) (lf 31339772813337) (lf 31339772813337)) (lf 16040714443) (lf 136905372803241)) (node (node (lf 29140078370853) (lf 3375473) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472877) (lf 136904298930391) (lf 62129856946281)))) (node (node (node (node (lf 1597573) (lf 132507057856689) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 3473789) (lf 1368103) (lf 1368103)) (lf 106115691405471) (lf 52233044189267)) (node (node (lf 1450129) (lf 141304359002305) (lf 1450129) (lf 1450129)) (node (lf 7315234859) (lf 16107044871) (lf 7315234859) (lf 7315234859)) (lf 112713432342723) (lf 123710025195727)) (node (node (lf 84122774184073) (lf 3244321) (lf 84122774184073) (lf 84122774184073)) (node (lf 3691405331) (lf 139649252048936) (lf 3691405331) (lf 3691405331)) (lf 120410416439491) (lf 127558718357668)) (node (node (lf 6375858207) (lf 3195211) (lf 6375858207) (lf 6375858207)) (node (lf 136901614182553) (lf 126458065109076) (lf 136901614182553) (lf 136901614182553)) (lf 132506252353743) (lf 62129722662957))) (node (node (node (lf 73735) (lf 2040039) (lf 73735) (lf 73735)) (node (lf 6715398561535624495238) (lf 12214255621) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9371806279240076607646) (lf 122060489179290)) (node (node (lf 29138736029715) (lf 9482770504547611443392) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906349229) (lf 1573009) (lf 15906349229) (lf 15906349229)) (lf 56629748359235) (lf 1585320401457348688)) (node (node (lf 50031738740763) (lf 3522857) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464596172608667668) (lf 12886392886) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 13758980293) (lf 1071984270166769830)) (node (node (lf 10625473221738958618640) (lf 3391835) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 105015911211163) (lf 131956025983066) (lf 105015911211163) (lf 105015911211163)) (lf 51132995624981) (lf 139104396091621))) (node (node (node (lf 368669) (lf 141303956185305) (lf 368669) (lf 368669)) (node (lf 97318121824421) (lf 15301910628) (lf 97318121824421) (lf 97318121824421)) (lf 141300197630113) (lf 68725718556701)) (node (node (lf 99516339658901) (lf 3211529) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 16912449553) (lf 16040468655) (lf 16040468655)) (lf 44535120453701) (lf 123709622460577)) (node (node (lf 1286173) (lf 3408183) (lf 1286173) (lf 1286173)) (node (lf 11437260579116744491030) (lf 119859250413626) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6375989323) (lf 136905372803303)) (node (node (lf 6644080675) (lf 3457381) (lf 6644080675) (lf 6644080675)) (node (lf 106115557187765) (lf 16644882534) (lf 106115557187765) (lf 106115557187765)) (lf 990910679573102740) (lf 16175194343))) (node (node (node (lf 9961593105864873607174) (lf 139104060407996) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 32438613270563) (lf 12214255623) (lf 32438613270563) (lf 32438613270563)) (lf 13624729795) (lf 139103053717709)) (node (node (lf 118208171548823) (lf 3227925) (lf 118208171548823) (lf 118208171548823)) (node (lf 106114751783081) (lf 138548666662936) (lf 106114751783081) (lf 106114751783081)) (lf 8560262142083443769540) (lf 59930162520101)) (node (node (lf 12684894365) (lf 3547567) (lf 12684894365) (lf 12684894365)) (node (lf 106115288719541) (lf 2031808) (lf 106115288719541) (lf 106115288719541)) (lf 8781650092566125297862) (lf 9150666052579048063144)) (node (node (lf 88253503491431971867082756) (lf 3482023) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 7084401006900703232156) (lf 123709622493385) (lf 13577312605488510992464)))) (node (node (node (node (lf 1335443) (lf 132506789224625) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 3383707) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117039) (lf 12765570287955625000986)) (node (node (lf 1812111379) (lf 141304224751841) (lf 1812111379) (lf 1812111379)) (node (lf 4094009381) (lf 16912449543) (lf 4094009381) (lf 4094009381)) (lf 125907840311491) (lf 123710025162911)) (node (node (lf 119307817394325) (lf 3424547) (lf 119307817394325) (lf 119307817394325)) (node (lf 31339638579237) (lf 109963242962996) (lf 31339638579237) (lf 31339638579237)) (lf 981897982156300482) (lf 61029942616103)) (node (node (lf 14966595743) (lf 3211601) (lf 14966595743) (lf 14966595743)) (node (lf 9150449853405433495704) (lf 139652204838996) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 132506252353737) (lf 68726792429613))) (node (node (node (lf 1122439) (lf 2089175) (lf 1122439) (lf 1122439)) (node (lf 1384489) (lf 1572869) (lf 1384489) (lf 1384489)) (lf 106115691389105) (lf 68725987057755)) (node (node (lf 29139004497941) (lf 3219847) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719399) (lf 1753233) (lf 3288719399) (lf 3288719399)) (lf 113812943986883) (lf 1585320401323032608)) (node (node (lf 102815008792731) (lf 3260715) (lf 102815008792731) (lf 102815008792731)) (node (lf 103366442524836) (lf 119858981978166) (lf 103366442524836) (lf 103366442524836)) (lf 14832771277) (lf 57731273498665)) (node (node (lf 123705863954585) (lf 3277151) (lf 123705863954585) (lf 123705863954585)) (node (lf 103366643761306) (lf 125359358771296) (lf 103366643761306) (lf 103366643761306)) (lf 1531270608053633044) (lf 139104396091565))) (node (node (node (lf 1679517) (lf 2072701) (lf 1679517) (lf 1679517)) (node (lf 128105521160359) (lf 16107217008) (lf 128105521160359) (lf 128105521160359)) (lf 9445602264933595480224) (lf 139103322218715)) (node (node (lf 6641530511650192507012) (lf 3244301) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226791) (lf 98966247473176) (lf 12819226791) (lf 12819226791)) (lf 12101532530700077023240) (lf 9445746397716005191840)) (node (node (lf 6241361947) (lf 3522871) (lf 6241361947) (lf 6241361947)) (node (lf 12416639127) (lf 131953878499386) (lf 12416639127) (lf 12416639127)) (lf 7449862223) (lf 128108608430249)) (node (node (lf 11208532131) (lf 3408231) (lf 11208532131) (lf 11208532131)) (node (lf 103916399665325) (lf 138554572243056) (lf 103916399665325) (lf 103916399665325)) (lf 14967038103) (lf 132507192058063))) (node (node (node (lf 1433735) (lf 210015244632158) (lf 1433735) (lf 1433735)) (node (lf 11745468587) (lf 1572871) (lf 11745468587) (lf 11745468587)) (lf 46734143692867) (lf 9298167940976811344028)) (node (node (lf 7896026205551489900678) (lf 3375385) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132503030833321) (lf 102265856147496) (lf 132503030833321) (lf 132503030833321)) (lf 8560262142083443769480) (lf 59930162274341)) (node (node (lf 14832607389) (lf 3227973) (lf 14832607389) (lf 14832607389)) (node (lf 136902151184567) (lf 119860189937736) (lf 136902151184567) (lf 136902151184567)) (lf 62128917192783) (lf 16040960203)) (node (node (lf 125905424130211) (lf 3424627) (lf 125905424130211) (lf 125905424130211)) (lf 9298010295745849426076) (lf 119311307448473) (lf 13577312604388730732592))))) (node (node (node (node (node (lf 548871) (lf 141303419363561) (lf 548871) (lf 548871)) (node (lf 125905692598437) (lf 3449251) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705567) (lf 136903761928345)) (node (node (lf 927837191354318982) (lf 17249067247) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11745452195) (lf 1753223) (lf 11745452195) (lf 11745452195)) (lf 46734412161093) (lf 69825498701915)) (node (node (lf 31338296188951) (lf 3522841) (lf 31338296188951) (lf 31338296188951)) (node (lf 8855301943827497320592) (lf 119858042454056) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1486237360290627659) (lf 13134568226422339960868)) (node (node (lf 4228128799) (lf 3342663) (lf 4228128799) (lf 4228128799)) (node (lf 136902151184565) (lf 16644636744) (lf 136902151184565) (lf 136902151184565)) (lf 101553310987325458780586000) (lf 15973843114))) (node (node (node (lf 172037) (lf 9445818464106941382832) (lf 172037) (lf 172037)) (node (lf 88859811120685952352403462) (lf 3539327) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200551833775) (lf 122610379350171)) (node (node (lf 5570256915) (lf 141303956250849) (lf 5570256915) (lf 5570256915)) (node (lf 12684992683) (lf 11275477032) (lf 12684992683) (lf 12684992683)) (lf 125908377247941) (lf 9371954918371161129118)) (node (node (lf 7969714099905612644488) (lf 3211559) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33538930286629) (lf 125356405981236) (lf 33538930286629) (lf 33538930286629)) (lf 5436448837) (lf 13208364209916567142438)) (node (node (lf 14966579351) (lf 3375445) (lf 14966579351) (lf 14966579351)) (node (lf 11584834534455804051482) (lf 16107880560) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 6107603027) (lf 16175177933))) (node (node (node (lf 79790579942186610048679940) (lf 1144050660230742198) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31338833158153) (lf 1753093) (lf 31338833158153) (lf 31338833158153)) (lf 106115557171377) (lf 68725718605853)) (node (node (lf 83418980732527781374738436) (lf 3416479) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468971) (lf 15301640209) (lf 7449468971) (lf 7449468971)) (lf 118211393151171) (lf 141302345490641)) (node (node (lf 102815008776339) (lf 3375413) (lf 102815008776339) (lf 102815008776339)) (node (lf 1499191) (lf 16644489270) (lf 1499191) (lf 1499191)) (lf 8707854109071898132676) (lf 62129454227497)) (node (node (lf 123708011454617) (lf 3473761) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723570860085) (lf 139653010145376) (lf 68723570860085) (lf 68723570860085)) (lf 119311307415701) (lf 69826572574823))) (node (node (node (lf 647185) (lf 1711436585126035516) (lf 647185) (lf 647185)) (node (lf 6789194545579406164104) (lf 17046741118) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5033730115) (lf 139103053766861)) (node (node (lf 30238247673875) (lf 3211535) (lf 30238247673875) (lf 30238247673875)) (node (lf 62125695688745) (lf 116558433779736) (lf 62125695688745) (lf 62125695688745)) (lf 119311039013061) (lf 6778806339)) (node (node (lf 6241361941) (lf 3506491) (lf 6241361941) (lf 6241361941)) (node (lf 855785096552431766) (lf 14228652116) (lf 855785096552431766) (lf 855785096552431766)) (lf 16040730831) (lf 136904835899561)) (node (node (lf 29139809902627) (lf 3309933) (lf 29139809902627) (lf 29139809902627)) (lf 106115557138605) (lf 136903762043093) (lf 17114718383)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507191877809) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412490009117514285188) (lf 3391869) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 11732696719070832476190) (lf 9150593986187843141784)) (node (node (lf 663569) (lf 17114587327) (lf 663569) (lf 663569)) (node (lf 1417261) (lf 15301927012) (lf 1417261) (lf 1417261)) (lf 97926090784102505085681668) (lf 69825364451359)) (node (node (lf 10330428896601853558792) (lf 3277083) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3557187619) (lf 131952670539816) (lf 3557187619) (lf 3557187619)) (lf 120410282221763) (lf 130307497435301)) (node (node (lf 6375596059) (lf 3457353) (lf 6375596059) (lf 6375596059)) (node (lf 106115288604825) (lf 119860995244116) (lf 106115288604825) (lf 106115288604825)) (lf 132505178595533) (lf 1941613))) (node (node (node (lf 1220741) (lf 679987) (lf 1220741) (lf 1220741)) (node (lf 100617059377319) (lf 1187973) (lf 100617059377319) (lf 100617059377319)) (lf 9371810785588751548574) (lf 122060556427418)) (node (node (lf 10403111059) (lf 9482770506747171700960) (lf 10403111059) (lf 10403111059)) (node (lf 15906250925) (lf 12482723857) (lf 15906250925) (lf 15906250925)) (lf 8412670172895966150788) (lf 53332690051153)) (node (node (lf 7969822190145161560200) (lf 3424553) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363464596172608782356) (lf 138550545711156) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7315497029) (lf 16040911015)) (node (node (lf 53328528793629) (lf 3490133) (lf 53328528793629) (lf 53328528793629)) (node (lf 105016045559979) (lf 123159932829786) (lf 105016045559979) (lf 105016045559979)) (lf 6107586579) (lf 15906676909))) (node (node (node (lf 6198790635083801870468) (lf 16712016089) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826474012186542088) (lf 15033171973) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 141300197728433) (lf 68725987057741)) (node (node (lf 99516339626131) (lf 3547567) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702699) (lf 16107044881) (lf 11879702699) (lf 11879702699)) (lf 8486466157489772093574) (lf 141302345474257)) (node (node (lf 837756402579759250) (lf 3506485) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11437260579666835947558) (lf 109963645616186) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 6376005711) (lf 136904835916005)) (node (node (lf 1335331) (lf 3375461) (lf 1335331) (lf 1335331)) (node (lf 68723570810909) (lf 138553766936676) (lf 68723570810909) (lf 68723570810909)) (lf 120960776315028) (lf 69826572574767))) (node (node (node (lf 385055) (lf 140754468831452) (lf 385055) (lf 385055)) (node (lf 8560118009301034123400) (lf 11274616839) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 97322144410151951708749891) (lf 123709890928797)) (node (node (lf 100615582834835) (lf 3326223) (lf 100615582834835) (lf 100615582834835)) (node (lf 11216124826914660876304) (lf 126454038577176) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 128107668971721) (lf 13060754226330580041762)) (node (node (lf 12684861595) (lf 3309885) (lf 12684861595) (lf 12684861595)) (node (lf 31339772715033) (lf 15302393956) (lf 31339772715033) (lf 31339772715033)) (lf 14966972615) (lf 132506789159081)) (node (node (lf 55528357437477) (lf 3408241) (lf 55528357437477) (lf 55528357437477)) (lf 139101174472861) (lf 123709622509721) (lf 62129856946225)))) (node (node (node (node (lf 1204359) (lf 141303419347153) (lf 1204359) (lf 1204359)) (node (lf 30239321546787) (lf 3506557) (lf 30239321546787) (lf 30239321546787)) (lf 140200686117051) (lf 52233044189211)) (node (node (lf 1712273) (lf 141304358904033) (lf 1712273) (lf 1712273)) (node (lf 3288703013) (lf 16107233392) (lf 3288703013) (lf 3288703013)) (lf 117111478853827) (lf 140202833862875)) (node (node (lf 119307817394327) (lf 3277089) (lf 119307817394327) (lf 119307817394327)) (node (lf 3959840803) (lf 100067638165556) (lf 3959840803) (lf 3959840803)) (lf 13893198019) (lf 129757741613220)) (node (node (lf 10805829787) (lf 3342667) (lf 10805829787) (lf 10805829787)) (node (lf 7084382990303170461848) (lf 131955623329876) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 123709085556937) (lf 68727060930637))) (node (node (node (lf 188423) (lf 2040023) (lf 188423) (lf 188423)) (node (lf 8486285992611741450374) (lf 12214902838) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691421881) (lf 1810525)) (node (node (lf 46730922074131) (lf 3162371) (lf 46730922074131) (lf 46730922074131)) (node (lf 8707709976289488486564) (lf 14227767313) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630151028807) (lf 1585320401457348640)) (node (node (lf 50031738707987) (lf 3162411) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916265447589) (lf 109963377180726) (lf 103916265447589) (lf 103916265447589)) (lf 14832738507) (lf 1908841)) (node (node (lf 10625756950164884652048) (lf 3440987) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 104466222637226) (lf 16644784218) (lf 104466222637226) (lf 104466222637226)) (lf 46734814781461) (lf 132507057823949))) (node (node (node (lf 630813) (lf 141303956185273) (lf 630813) (lf 630813)) (node (lf 101716168335525) (lf 15435874309) (lf 101716168335525) (lf 101716168335525)) (lf 7121298999747529801888) (lf 105180088500219139439820828)) (node (node (lf 117108525703317) (lf 3227913) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 17046683665) (lf 11745452199) (lf 11745452199)) (lf 12101532530700077023300) (lf 141302345375905)) (node (node (lf 2214830107) (lf 3424567) (lf 2214830107) (lf 2214830107)) (node (lf 105015777091735) (lf 123157785346106) (lf 105015777091735) (lf 105015777091735)) (lf 7449731147) (lf 132506789404873)) (node (node (lf 2886000675) (lf 3506533) (lf 2886000675) (lf 2886000675)) (node (lf 106115557187757) (lf 138553901154406) (lf 106115557187757) (lf 106115557187757)) (lf 14967054551) (lf 17114734831))) (node (node (node (lf 1302673) (lf 1153060608667254972) (lf 1302673) (lf 1302673)) (node (lf 1342097980676988962) (lf 12214919222) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 111063963566275) (lf 139103053717661)) (node (node (lf 118209782161559) (lf 3277077) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030849705) (lf 139648178307096) (lf 132503030849705) (lf 132503030849705)) (lf 7969930299079227113608) (lf 59930430971973)) (node (node (lf 14832378013) (lf 3359043) (lf 14832378013) (lf 14832378013)) (node (lf 101717107974313) (lf 16913006716) (lf 101717107974313) (lf 101717107974313)) (lf 1712209) (lf 9150634525732254580904)) (node (node (lf 88255274378863047984037892) (lf 3506545) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9298023808194401697964) (lf 136904298930389) (lf 13577312605488510992432)))) (node (node (node (node (lf 1597587) (lf 9445818464107210014928) (lf 1597587) (lf 1597587)) (node (lf 56628540153895) (lf 3408255) (lf 56628540153895) (lf 56628540153895)) (lf 140200686117023) (lf 12765570287955624935450)) (node (node (lf 3422724115) (lf 141304224751809) (lf 3422724115) (lf 3422724115)) (node (lf 7315234853) (lf 16912539772) (lf 7315234853) (lf 7315234853)) (lf 125908377182403) (lf 122610245099727)) (node (node (lf 101715094446217) (lf 3457315) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339638579221) (lf 116560312827956) (lf 31339638579221) (lf 31339638579221)) (lf 1679437) (lf 56631493189671)) (node (node (lf 10671579287) (lf 3244369) (lf 10671579287) (lf 10671579287)) (node (lf 1531963) (lf 14631485530) (lf 1531963) (lf 1531963)) (lf 8265082710607389065360) (lf 13429734148748914294828))) (node (node (node (lf 1237127) (lf 2089143) (lf 1237127) (lf 1237127)) (node (lf 26940786663461) (lf 1572997) (lf 26940786663461) (lf 26940786663461)) (lf 106115691389089) (lf 53332555816989)) (node (node (lf 46731190542357) (lf 3227907) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228259887) (lf 14630469649) (lf 4228259887) (lf 4228259887)) (lf 118210990497987) (lf 123710025212065)) (node (node (lf 120407194837147) (lf 3309867) (lf 120407194837147) (lf 120407194837147)) (node (lf 103366442524820) (lf 123157516910646) (lf 103366442524820) (lf 103366442524820)) (lf 15906513101) (lf 62129454243913)) (node (node (lf 123708011454623) (lf 3318163) (lf 123708011454623) (lf 123708011454623)) (node (lf 104466155389082) (lf 126458870415456) (lf 104466155389082) (lf 104466155389082)) (lf 12544200348022960848916) (lf 139104127590605))) (node (node (node (lf 1679533) (lf 68726792364093) (lf 1679533) (lf 1679533)) (node (lf 101716705222821) (lf 2031621) (lf 101716705222821) (lf 101716705222821)) (lf 9445602264933327044768) (lf 123709890977949)) (node (node (lf 7822122132367603810436) (lf 3260685) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452263) (lf 100065759117336) (lf 16040452263) (lf 16040452263)) (lf 12101532530700077006856) (lf 9445746397716005126304)) (node (node (lf 2214830101) (lf 3211577) (lf 2214830101) (lf 2214830101)) (node (lf 105015642742935) (lf 16644522042) (lf 105015642742935) (lf 105015642742935)) (lf 100949364644900102929465414) (lf 136905372803301)) (node (node (lf 11476967587) (lf 3424615) (lf 11476967587) (lf 11476967587)) (node (lf 103916399665309) (lf 139654083887216) (lf 103916399665309) (lf 103916399665309)) (lf 14430036119) (lf 132507192058031))) (node (node (node (lf 1695879) (lf 210015244632126) (lf 1695879) (lf 1695879)) (node (lf 102815948431523) (lf 1572999) (lf 102815948431523) (lf 102815948431523)) (lf 55530236715075) (lf 9298167940976811278492)) (node (node (lf 7896026205551422750854) (lf 3408153) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132504104607917) (lf 12886278184) (lf 132504104607917) (lf 132504104607917)) (lf 8560262142083443753096) (lf 13134568226422340206660)) (node (node (lf 8117414157133615939732) (lf 3342661) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101717107875993) (lf 123158724870216) (lf 101717107875993) (lf 101717107875993)) (lf 53331750395977) (lf 16040960171)) (node (node (lf 99517413499043) (lf 3473779) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808193998979228) (lf 136903762026649) (lf 132507192107241))))) (node (node (node (node (node (lf 286739) (lf 132507192074449) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 3187075) (lf 125906229469349) (lf 125906229469349)) (lf 69823216672815) (lf 8265118743802991411352)) (node (node (lf 139273) (lf 17249067231) (lf 139273) (lf 139273)) (node (lf 12550791339) (lf 14630469639) (lf 12550791339) (lf 12550791339)) (lf 55530505183301) (lf 69825498701903)) (node (node (lf 18143619751945) (lf 3162395) (lf 18143619751945) (lf 18143619751945)) (node (lf 8855301943827497287824) (lf 123156577386536) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 113813212455107) (lf 130307766132933)) (node (node (lf 6375612447) (lf 3375433) (lf 6375612447) (lf 6375612447)) (node (lf 101716973658265) (lf 138551887888456) (lf 101716973658265) (lf 101716973658265)) (lf 101553901283135817486237712) (lf 130857723052202))) (node (node (node (lf 303109) (lf 9445818463007429755056) (lf 303109) (lf 303109)) (node (lf 96218610196643) (lf 57349) (lf 96218610196643) (lf 96218610196643)) (lf 140200551833759) (lf 121510733373595)) (node (node (lf 82814444134824463330082835) (lf 141303956250817) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906218155) (lf 12080783412) (lf 15906218155) (lf 15906218155)) (lf 7822338331541218279556) (lf 9371954918370892693662)) (node (node (lf 7969822190145161576596) (lf 3227943) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538930286613) (lf 126455917625396) (lf 33538930286613) (lf 33538930286613)) (lf 6241787981) (lf 13208364209366475784230)) (node (node (lf 14966841503) (lf 3391829) (lf 14966841503) (lf 14966841503)) (node (lf 11584834534455803985946) (lf 2031830) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 5704933443) (lf 16175177901))) (node (node (node (lf 79791760533807327459983364) (lf 17249018089) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57728185999397) (lf 1753221) (lf 57728185999397) (lf 57728185999397)) (lf 106115557171361) (lf 53332555767885)) (node (node (lf 86321931657363) (lf 3449251) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243495) (lf 15302008932) (lf 4228243495) (lf 4228243495)) (lf 7896134315035445444742) (lf 123710025113761)) (node (node (lf 120407194820755) (lf 3391797) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638441930791) (lf 138550679928886) (lf 34638441930791) (lf 34638441930791)) (lf 1695823) (lf 57731139051561)) (node (node (lf 7084274890716363292816) (lf 3490145) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 68723570860077) (lf 126459138850916) (lf 68723570860077) (lf 68723570860077)) (lf 121510330671253) (lf 62129856897103))) (node (node (node (lf 253959) (lf 141304224653533) (lf 253959) (lf 253959)) (node (lf 8560118009301034123428) (lf 139271) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644342851) (lf 139103053766813)) (node (node (lf 30238650343447) (lf 3244303) (lf 30238650343447) (lf 30238650343447)) (node (lf 62125695672361) (lf 14362542104) (lf 62125695672361) (lf 62125695672361)) (lf 128107132035269) (lf 6778806307)) (node (node (lf 6241624093) (lf 3522875) (lf 6241624093) (lf 6241624093)) (node (lf 1515577) (lf 1753280) (lf 1515577) (lf 1515577)) (lf 13893198023) (lf 128108474212521)) (node (node (lf 55528088969251) (lf 3342701) (lf 55528088969251) (lf 55528088969251)) (lf 106115557138589) (lf 119311441764505) (lf 9372026984762097385646)))) (node (node (node (node (lf 1204357) (lf 141303419347177) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 3416479) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691405495) (lf 9150593986187708924056)) (node (node (lf 1187977) (lf 140203773386943) (lf 1187977) (lf 1187977)) (node (lf 3020251173) (lf 15435874311) (lf 3020251173) (lf 3020251173)) (lf 97926681079912863791333380) (lf 12913153249393756454942)) (node (node (lf 10330428900450345582600) (lf 3178785) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3557187603) (lf 16644374568) (lf 3557187603) (lf 3557187603)) (lf 13758980291) (lf 129757943210180)) (node (node (lf 4228112407) (lf 3490121) (lf 4228112407) (lf 4228112407)) (node (lf 136902151184553) (lf 123159530176596) (lf 136902151184553) (lf 136902151184553)) (lf 123709085573321) (lf 68727060930661))) (node (node (node (lf 1351813) (lf 203416228479026) (lf 1351813) (lf 1351813)) (node (lf 127005338443943) (lf 11275378728) (lf 127005338443943) (lf 127005338443943)) (lf 9371810785588751483038) (lf 999920078253801626)) (node (node (lf 84672462880915) (lf 9482770506747171700928) (lf 84672462880915) (lf 84672462880915)) (node (lf 12684992677) (lf 12483436602) (lf 12684992677) (lf 12684992677)) (lf 8412670172896167501956) (lf 53332690051105)) (node (node (lf 1269787) (lf 3457321) (lf 1269787) (lf 1269787)) (node (lf 11363446580124630417428) (lf 139650057355316) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7315628109) (lf 131407143297191)) (node (node (lf 53328528793625) (lf 3539285) (lf 53328528793625) (lf 53328528793625)) (node (lf 105016045559963) (lf 125358956118106) (lf 105016045559963) (lf 105016045559963)) (lf 12470404363979179180050) (lf 16980484301))) (node (node (node (lf 7379382255801213173892) (lf 16712016057) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89464347826477860678582280) (lf 15033475168) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 141300197728417) (lf 68725987057693)) (node (node (lf 117108525670547) (lf 3383707) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702695) (lf 2031633) (lf 11879702695) (lf 11879702695)) (lf 8486466157489704943750) (lf 123709890896033)) (node (node (lf 981871590655615122) (lf 3522869) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11437260579666835947542) (lf 116560715481146) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7449747535) (lf 128108608659657)) (node (node (lf 2617548835) (lf 3391845) (lf 2617548835) (lf 2617548835)) (node (lf 11658617006051033448476) (lf 139653278580836) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 118761551593620) (lf 69826438291535))) (node (node (node (lf 647199) (lf 140754468831420) (lf 647199) (lf 647199)) (node (lf 8560118009301034107016) (lf 11275395112) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13356277955) (lf 139103322218701)) (node (node (lf 118207768879251) (lf 3473683) (lf 118207768879251) (lf 118207768879251)) (node (lf 97318524526761) (lf 131951596797976) (lf 97318524526761) (lf 97318524526761)) (lf 119311039013001) (lf 1876069)) (node (node (lf 14832345243) (lf 3277119) (lf 14832345243) (lf 14832345243)) (node (lf 31339638497305) (lf 15436611686) (lf 31339638497305) (lf 31339638497305)) (lf 16040714439) (lf 136904835670185)) (node (node (lf 55528894308389) (lf 3441009) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971885) (lf 136903762043081) (lf 62129856913489)))) (node (node (node (node (lf 1335431) (lf 141303419314385) (lf 1335431) (lf 1335431)) (node (lf 56627600613411) (lf 3539325) (lf 56627600613411) (lf 56627600613411)) (lf 106115691372719) (lf 51133398278171)) (node (node (lf 1204243) (lf 141304358904001) (lf 1204243) (lf 1204243)) (node (lf 4094042157) (lf 2031623) (lf 4094042157) (lf 4094042157)) (lf 125907571876035) (lf 123710025195679)) (node (node (lf 88520954912905) (lf 3359011) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959840787) (lf 102266661453876) (lf 3959840787) (lf 3959840787)) (lf 14698537163) (lf 1062977070777794724)) (node (node (lf 10805829783) (lf 3359055) (lf 10805829783) (lf 10805829783)) (node (lf 9150449853405433594024) (lf 16644735060) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 132505178579145) (lf 68727060930605))) (node (node (node (lf 319495) (lf 2039991) (lf 319495) (lf 319495)) (node (lf 8486322024707362447494) (lf 12482723845) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691421873) (lf 53332555817045)) (node (node (lf 29139004465171) (lf 3187075) (lf 29139004465171) (lf 29139004465171)) (node (lf 1433647) (lf 14228267092) (lf 1433647) (lf 1433647)) (lf 12027628456416746422278) (lf 12986944728738600452128)) (node (node (lf 10404224882845128286226) (lf 3195179) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 101716973625493) (lf 116560447045686) (lf 101716973625493) (lf 101716973625493)) (lf 15906480331) (lf 62129454243941)) (node (node (lf 106113677910173) (lf 3490139) (lf 106113677910173) (lf 106113677910173)) (node (lf 104466222637210) (lf 138553095848026) (lf 104466222637210) (lf 104466222637210)) (lf 1531274456545771588) (lf 132507057823917))) (node (node (node (lf 9887797121271134814212) (lf 136904835801273) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 92919941079177) (lf 15436128358) (lf 92919941079177) (lf 92919941079177)) (lf 9445602264933595545776) (lf 123709890978005)) (node (node (lf 117110136316053) (lf 3178765) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226795) (lf 17046839422) (lf 12819226795) (lf 12819226795)) (lf 99135754491495030974873608) (lf 9445746397716005191888)) (node (node (lf 1946378261) (lf 3473719) (lf 1946378261) (lf 1946378261)) (node (lf 12819308727) (lf 125356808634426) (lf 12819308727) (lf 12819308727)) (lf 6375989319) (lf 132506789404841)) (node (node (lf 6644129827) (lf 3539301) (lf 6644129827) (lf 6644129827)) (node (lf 106115557187741) (lf 139653412798566) (lf 106115557187741) (lf 106115557187741)) (lf 14564384919) (lf 16175194319))) (node (node (node (lf 1433745) (lf 2089087) (lf 1433745) (lf 1433745)) (node (lf 1342104577880981547) (lf 12482723847) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 1613893) (lf 9298167940976811344076)) (node (node (lf 118209782145171) (lf 3211543) (lf 118209782145171) (lf 118209782145171)) (node (lf 132504104607919) (lf 98967321215016) (lf 132504104607919) (lf 132504104607919)) (lf 8560226109437932765320) (lf 59930430971941)) (node (node (lf 12684861589) (lf 3391811) (lf 12684861589) (lf 12684861589)) (node (lf 106115288719529) (lf 17047224446) (lf 106115288719529) (lf 106115288719529)) (lf 53331750412361) (lf 9150666052579047833768)) (node (node (lf 95119098552483) (lf 3359091) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808194401697948) (lf 123709622493337) (lf 13577312605488510795824)))) (node (node (node (node (lf 1597603) (lf 9445818464107210014896) (lf 1597603) (lf 1597603)) (node (lf 56628003266595) (lf 3441023) (lf 56628003266595) (lf 56628003266595)) (lf 105015911309471) (lf 12765561280206010400794)) (node (node (lf 5570207763) (lf 141304224686305) (lf 5570207763) (lf 5570207763)) (node (lf 7315365933) (lf 17046683655) (lf 7315365933) (lf 7315365933)) (lf 117111747322053) (lf 122610245099679)) (node (node (lf 119309428007061) (lf 3178789) (lf 119309428007061) (lf 119309428007061)) (node (lf 33538661834789) (lf 14362771508) (lf 33538661834789) (lf 33538661834789)) (lf 5436448843) (lf 13208364209916567371846)) (node (node (lf 12819095707) (lf 3342673) (lf 12819095707) (lf 12819095707)) (node (lf 34638710399003) (lf 15034138720) (lf 34638710399003) (lf 34638710399003)) (lf 8855378520966094717072) (lf 13429788191944442740780))) (node (node (node (lf 1368199) (lf 1892567) (lf 1368199) (lf 1368199)) (node (lf 31338833174565) (lf 13422862408) (lf 31338833174565) (lf 31338833174565)) (lf 141300197744825) (lf 68725718605909)) (node (node (lf 46732801155093) (lf 3285391) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449485359) (lf 14630920282) (lf 7449485359) (lf 7449485359)) (lf 127007083520195) (lf 123710025179345)) (node (node (lf 102814874558611) (lf 3178801) (lf 102814874558611) (lf 102814874558611)) (node (lf 101167217803412) (lf 125356540198966) (lf 101167217803412) (lf 101167217803412)) (lf 14832738501) (lf 62129454243881)) (node (node (lf 106113677893785) (lf 3375457) (lf 106113677893785) (lf 106113677893785)) (node (lf 1548349) (lf 131956428636256) (lf 1548349) (lf 1548349)) (lf 1531274456545656852) (lf 139104127590573))) (node (node (node (lf 918828892453732484) (lf 208915598770268) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289445) (lf 2031749) (lf 128104984289445) (lf 128104984289445)) (lf 9445602263833815416992) (lf 121510733455565)) (node (node (lf 7822230218758660702340) (lf 3293453) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040583343) (lf 102264782405656) (lf 16040583343) (lf 16040583343)) (lf 114912455614661) (lf 9445746397715736690848)) (node (node (lf 4093911069) (lf 3359035) (lf 4093911069) (lf 4093911069)) (node (lf 12819292327) (lf 138550948364346) (lf 12819292327) (lf 12819292327)) (lf 14027448523) (lf 132506789388489)) (node (node (lf 11476983971) (lf 3457383) (lf 11476983971) (lf 11476983971)) (node (lf 139100906021045) (lf 16913465468) (lf 139100906021045) (lf 139100906021045)) (lf 999917878962077846) (lf 16040911055))) (node (node (node (lf 1433759) (lf 210015244501054) (lf 1433759) (lf 1433759)) (node (lf 11611234467) (lf 13422362631) (lf 11611234467) (lf 11611234467)) (lf 46734412128323) (lf 9298154428528259072156)) (node (node (lf 1253401) (lf 3424537) (lf 1253401) (lf 1253401)) (node (lf 132504104607913) (lf 109962437656616) (lf 132504104607913) (lf 132504104607913)) (lf 1663051) (lf 13134568226422340206628)) (node (node (lf 1302559) (lf 3162439) (lf 1302559) (lf 1302559)) (node (lf 136901614297241) (lf 125357748158536) (lf 136901614297241) (lf 136901614297241)) (lf 62127843418185) (lf 15906463915)) (node (node (lf 125905692565667) (lf 3506547) (lf 125905692565667) (lf 125905692565667)) (lf 1564735) (lf 136904298930377) (lf 141303419363565))))))
set_option maxRecDepth 524288 in
private def p2466332 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36160af86b492b725cc4ad4d8393be1c7a6c0c7c30f0935fe24485be9a530e3422a4aaf812602441ff8aaf1a521172557c09301222aba6bec8351575260e37187c5105e21ec4c189fa9af728843fc89f193e627c26bcc58309a9316e3af8cac935b26b462d832c9aef1d7c4134d758ea21c3a473c8e700e535ce03988e913d224540d94d718f86208a64ccc990d69271e4e489c69adf0a241de4d6d8f1a1c426b5c3c510c535a63e2887a9acf30ec5054d6590561c826b1c7f3143328646b0ca1b13d5357e3f387829abb035c0964d5b99aa218a6acc85f19aa21ea6abca0d138134b62588d2c9aa702c46a948c993e223244e286b29aab03441a04397872e035c1cd4d5388ee173a668c1ef1869254666889509aa307bc3804d419a822aea6a7c7c310f5353611e87f49a971d343f34d498f1a1bf26a3c0bf065d351610e87209a87160c3594d41906a2b42462c21d105e1c8446289f89a7f0d3469eca1f12ab28144aa4d3b943e34e650289dc9a6f07bc1958c59186d34d607a8379025534ce3d1886e9a630efc4314d2f8f862082696c7c30e3d34ae330862a9a530dec5554d278cb621c203bc093012201dc03a845d106e20c421948c7918e2742692c5830fe5348e2c187fa955f0ffc200845b07b22aba690c37308bd347e24386fc9a3b169c2d48bfe91f7254450d88fa9173282445c4c0b981601ca68dc0bb06593466341862c91af235c02b4d17817e16e2602cc5f0df922de45b8c049a2b0efc22d4d13942a232c2dc4d11817e0cb2687c4890dfa274c2db4991940e26421fbc4710a6612b21fac3f700b20fd2638c8a11a1e318c3dc8c709a1f21c443786751951343637187d317a5233e4318a0b119e28645f94d0b865e0cc41b383bf08bd32ae2cc8caa98c70fb46314d098a7a14e43874d059a0a19bc3de886c9a0b31dc6824d07838619c436d4d0590da21bc3388c629a0714fc2534d01977617ac5d04cff99fe2df42f58b7899ff17bc2ff8b9e99f714fc2564cf199e233ec57f874516fd33ee3a48743161133c66788bc899ef33dc3de87bf19f533f63898a528f7733dc3dd87b919f7304c02f8cf987da21c267bc86d10de0fac6094cf586de010c0874cf3975617945cd4cf197061d1c5864cef99da2e043a38b0a99db1ce439d8afe99d7065c0d1845a9827199c6094ce9871a07140954ce78c021b7a669c3e90679251e669894699cb1a6436b4c8b82ea150c6454ce3904e0b4c40e4ce1844e09aa4c6c9f31319337e3c6870e99bb128c2e94cdb855e017a66cc66717f1335e42f8cd598ae282a669ca0f1255334650d89cc999f30ec4e64a558e6a1d4c3ae8ccf14a932ce6598a5c999f3134528440b80e6102c4b7c8e913d225ba666c2070ec21c42665c7a310d933263308872998f31b45194cc58f421c424b4c54d12d1330e1c08c8298d70e046354cc18052009463a4cbf87a60cea476c38105fe1152461c073118623b265ec3c5074932ee1ef88729973052c1de49338f6a017a466c8cd126532de3e7887a925b28144964cb5994a218a659c835148932c662f8c36995f0fa419d4c4d8052009c6264cad89461c3a655c7b5104d32a63dc8c8a994f20dc5194ca5918e2522651c8c7135132863e286e30e3d327e3718722993b1b8c3e287370e41326e43d8c9998ae26fa64bc027004a008c0878333192b323447e45498a92140a649c2db0109305e60b8a1899230ae413a4c8f89621c7a4b4c54f10f50f464b483d0991b283c4a349cf941e273a645c7bb00bd32265fd8928920727244814c87893e1722483ca07120d321643f855b10f92396039813911ca2426504890899070bfc22e4c81840e1d9c3884c7f894a017a63ec94b049a24be464892e98f71a7428b863298f312642e44c778f7e017a63ac6490b7d31ce4848a0911ed31c6339886c941b283c5064c6f98ae2512462c8c513b531b64218a4498d70bfc22f4c698a3218ca633c6570c59253e466894e98cb0e3c17f826c98c70fac02f48cb919626b2630c70118bf16ec4e9c9d313e626aa62ec9ad18b727244a649a7941e269a62ccc1f1295315e50d8a1898ab081c19d4c53917e04e2628c63b10c5313e25a871e989b1b8c3804c4b927e312645b893504e9249e5018926988f0e8c4afc8cf12bd31160138025065d263e465898e98871ea44374983940a287a49dca03130522ee03988e5117624dc13a48bf921a22fc49d827498830fa44374c3f93d224ea61ec30b078a0caa61dca1b13b130e629f805e986f12243804c358dc61bfa619c3e500bd30a629a8c2898631c4c38885410f6e017a617c7130e2215042534c2d85121e2a615c5370c6130a629b886c93bf27cc4ef4c27816216e2612c3b7034e18b2611c14b0c59308620983b6983f23244e94c1d843a0d3260dc5430f05306605c85b8982f233c4d24c158e2a1c3c3b2820a97fb00340f88bfc9827199402f4c1187c62fe2607c7850f160acc29b805e981b0b6c0f04c0b91ca302602b88d991762362603c8b70172301645a800c980714643c44c0181822ffe0068bfd80ae22d450388d697f7286c4a84bf98f621ebc02f4bf78a2e1a843154bf587a60eda5f9c40110f92fc62448b7c8a27144c23a4bef8442088c5f6c00d00e622e450488e497d7239403948c7918e28425f4c4710f052f9e1be812a97cb2f2c5e9873717b1) (ReplayFast.packedGroup 6 0x28163c182a70f15280e151820a94032d5431d8b5283db07b461a49ff8e76365a4fec8a31a0927ee39b8ca08043296c01049f9948e27e24fbca3d13ed27ce51a89f293d329844f449cb94be272a4e4ca65139126f651889bc936f295c4db49b394a626ca4d8ca2f1361268e51c89a292e328b44b8403b805600ea042c02f1b8901460158050809b00ac026404f8056013a023c087008d011604380448093021c02440478066011a022c033008901260198048803300640424017802e021200ac0150109008654a802093f32a1401049f794fa00824f9ca75004127a654e802093972a6401049c9954200824deca71004126de548802093672a3401049b194de00824d1ca79004125c6534802080f701ec010407980f20082020c041004100fe01f8020807700ec010407d80fa008201ec03d0041015e4b88056801b25c40064073937a01ca46ec9e911b923064f488c0917b280c45e49219406248247cca0311f123ce50188f291ab280c46a49939412264a49bca09126d1bb650386ec922f281c48b4935940e24d248eca05123923a650288e89343283c4fc446d941e11b2475ca0f11d5265e50789b292c3283c4b0491b9436246a2aeca1b0ab923be50d88ee91c3286c4704973943626c24b3c97312cd24164b9890492ef27244db41d993e60762417ca01105d25d64ff882e923b27ec417491b93ee20ba48cc9fd105d1bb64e586ec8b5f268c2d74917934216ba2aec9970ab911b64bb846c91df25d423641d9923a0762475c91903b123a648d81d891c3245c0ec40a791de029a039c8eb00e52376474807280af238402b48db91b6015a460c8dd00ad0036460800c917b22f40064d6789461c4a69bc7371acd10363e2840c9a1f1d1c69b4ccf8dc6333a645c7391a1d2fbe01b8bee8123024464547bb91421eea45ac0271169378e1c98de89bbf0e4c6ef4cd18e763342683c8a31a0d03a601a80e885d7022c17542ed81160bb20d9c089036506d604481b4818b009406242e981160ba20f9c02703e507d601381f4844b00dc11244b7807212da25cc0390971123e014848e891b00a42464491805212422c2c08d0b09011e0118046808b008c0224589811a16222c3c08d0b0d01260118048818700940614dc58546378a6d5c89d1bd5340e1c28cbe99f70e046e24095812a36aa2d1c0311a0516860188cfa899f010426744c78082131a265c0410995133602084cc8993010426444ab806212aa028c03b00a1167e04a85a28b3b02542ce4303812a168206dc0950b3d00b601680da81bf00b406f40dd805a0372070c02d01c1024e04983028603024c180430781260c1a0e3c091038d013601d804c809f00ec02741c98122072207cc03d01f103ee01e80fa846f00fc11b4233807e08ca07ec03d01f9129e01884a6860b024c18241cb8122072a11cc03f047108d601f8234895b00c425644a9806212a2257c031095d08460178210841b00bc106420f805e083a105c02f0415373e0488dce9bcb00b46f243f780620fda45ac6e30dd21bac00681f5116a281c48f4e4582f61a0402e83fc9c87012c0954e418a2e18aa71fc5170f1138f62c584f49c770f646934e39943221f271bc1bf08bd38d62b88563104938ce40f8565104d38c626987f29c5f145c3ef87829c5b145c2b94e2b8d061b62714c04b0259389e3d587169c4b1dfc3184949940a2522711c2050e2138860b484589c3f06841db4c8b90de322c4384e1d8f4a1e9c02f4e1b97f221ba70cc2810769238e47180729c2f142c3c14e158a7e1c52709c4db09ba118c2484e118c9e383e1e688629c1b0b2c164834c9c171024704c68910fd381e05d83cd065938161028e0385020ad2700c1650659237e02b89bd11bd37fe41486fc9bfb05e436c4dfb8c762e326fcc6d3104d37de40f853d104937d60cd845c9b8337043f94df38dc62e4245cc8b9001937c614382e091b30ba402b88d9128125ee501897a9bdf0af415d834c9bdb0a1c1da4979941225e26f5c3d910dd37a63b78de78c0a21626f2c0ab02d603826f1c1dd0421378602581229bbf012c302812a9bbb18ec42f4ddb809613f26ecc2a3076925be11086eb0e4110363e387c900e625bc2064dd785120ed26eac4970e1d374e5cb8dd1906a2e2a6b0c4b11ac1373e0ca8169039137360b483b69ac315d427a49d99ac227626e5c51508e937263b3870e9b8f22ac2cd88249b8b0f4c62a4dc38fea37064308dbf941a27b26dec4a10e1d36ee1de83b502da303a499c7b7126525fe503897e9b730c4420083a49b6f2fcc5994db58cc221c4216c62d0c560acc0b68c2900bd10ae216807f0855361650889c30c9e36144314d639ac62fca6d9c72513bb27745028a1f10f936c633a867300bd36be337867100bd36b619f833b02ee0372617cc2f00621c4a6d5c53d0b39343e3718d0e93f327e44174da983f61c42649c03f1925369e3ae87169b4b29f40424da386160c245984da18bca17326cbc1ef1b2e33426cfca99010936764188d9b90762e9a6ccc16d0c61238e50388e29b2f31641954ccf8e3e333c37e4d95805a00c42e84d9386160caa6c8c5b713a61c026c7c6fd13a327445028a1110bd363639b86fc935328144d44d8b918e1bfa6c4ca0513a123fe50288fe9b07360c5104d518dc61cec6a84d678f1e32846b3885e9b0f28444c5ca051315)) (q (ReplayFast.packedGroup 6 0x3c1419780bf147e1cd43a28aeb005e00c467e4aeb8e6a32a467b8cf115d60e446f347458e8a1cec78387bb1066295a783c83317a128fe05f878d1446271c50f8d89147e1c142458e8b1cf21ad2782ca1f12923adc1858c4512aa07bc51f8241848220dc7338f03967e28d467b4a3f8f1a288c4e38a2113e22b14015803114a61ecc2f7ca4714b6350c3f98a3f0aea1d8c2f784fc958b1e346548cf715162b145e48f018fea1fcc1728e5c9dff199c51e8bf89dfb09fc3c24efb945e2a9473b8afc9d6f0c2c1e180c10659290e2a48eb714862f7a77cc019002a00fa77bc32d02ae0e9277ac909126e09d41d48ef3813604e2778c7a11d353bbe3d687149ddb010c26e4e9b8e961c42521ce9b14853bae3c885810fe52b1e3d48ac69dd307bc3824eb78a923adc773c83517513ade75b8a429d4f0b14472442d90e210b44364ab781363a9a521ca43156e2d9473bce830cca199c73b4eb7873a36d66be89938cc221b43d489929b333b8c1d249938cc221c443682b31b2a36d44c9817700be30a431880ab1b2d264e15986611b2a17342e885f90a8212a402f84711b3115264c98549106a2caa2a4c5491d6e2f02772c6e90dd62fb2771c96714493b5e3a6875d177a1f145df45499326152441a8be094971ea438a4549949615244c94ecb8c96191c6044ec186163b0275dc32f0b6b20a42da87008a933b5c2a48ebb0d0a3b2a770c7c517e53b7e233848e9dbb07940f58d1c920326344804edb896227ea76ccc59065d3b2e41a8bb49d770e7441a88431c9d152651189c7143a265c50f89a906160e7441a8b9714ba2a5c5da85a50c6e1a1448e8d170c3618640988135026613fc2a48bcb1d761ea4437886d0f1205ec15282d90cf20a2c29f81dd0e29152623586e711720034488899503661adc28f85489d2f169c2d488b69d273a3475a8b329d1b2db43a68b6e9d1303d40934a4b9d12292c74b4acb8b5a22f2525ce8d13263a4c565868514952b2e7658ed7107e2b2a765ceb51d9620d474d4ed7906a2f7a547cac9151e302a76ac1ef1aa53a367468be29aa7273c64687011aa60cba769c5ab13413b460d986ba9d9f086c10b8bec9d9b179c2e44ecb90862d1a764c6390afb15f43594ec7907e2f4a762c7130e1e0ac41054d099a121672761c5c910ea12946314ec1878207ac1954ebf84a2093c0e782249d6f20d44c94abb8b5a16ac0998bec9327264c55d8ba91d6e2e9a75ec9c70d653aee3d4878310da21bc6148e9e9d6f2eac7348b8b173a2e7c31b8eb70eba1d343b18ba517462de475cc7c51936350a75bc7a910da21bc387853f1d3f05ec33c4e8f817e18dc2dc4abb9cd23a7c55d8b2d16222f8c41b8b471d1e3ad6682840106d23ace10e8eb19a7a399a757c40118393ab641b8b389d570e4442c4ea986d23072753c139018a23cc4854ea588020d3a751ca1d10f53a863ae8710957f03542e94993873a2afc4c94e9f9d362f7a55dca4715753a76202840318153a6e5b98e9994be2b447434abf948e2ea455dcabb1d0e2d9a525ca4b157e2edc7438b689d2f2cb45538a311d0e2c6274ac13517fd3a4e5888a2f154a3a1c57e4e9191e6236a747c83317a93a365328ad71d0e2dda745c08d01121ae2565ca5715963a1c5b74e899786293c5618b6b1d0f3a0c33a86731cef2fe4631886e9327264c1ff8e7710622e9a73bcb511cee2e9a742c30b134139de5c58e6917422eac5ce8b1f10fe169473b8a1c93272e9c4188b51163e264c5c54e8390da21c41f68bf89d0320dc59b499393262e8273fc837167d264e1858e69173a16944c98b131cfe26843718833161539fe50e8d05106e2be273ecd05134228724c9ce69132539ee41b8b3c9cf306cc735c8c11229264e0f785a5148e2eac5d48abb15722a0c5cf863716ce39dc4e08a1d1a0a21fc59c840508060dec735836f132539de18589a10dc620cc5d14e75906e2cea739c30b134e32344d0832f1b261b9437380c101720f0445b88d71ce3191c24585b69cdf243c0d94e6b8b4a18dc35986b512d2237448a81b302aa057430d85b9135226d24c9c87f1326270c4e08949132e39ac6c9499390fe100c202830b0d661ad44b481ab17d611644c983bf18c6364c28e894512e6246c30c86e50a0539b64c985029cd70e7c30d4e6997562e7c3428b9c9ccf0c441a64e6584f61e1a731cbc10c762ed2730c5630ada13ea72fc2891b7539762c0857b1815396e27284e91041396606c83e70679395e5e2863b177139560cd81c89ca724cc02f84a50e29394616c82dd03c1393e5a28b5d1a0a2f82726c2891c3a1e12725ce1d0f05392604185690f1628141454e47834a03ea6f5c56d099d37166e28b4a9bd310045994dc59a0a2cca6cbc1a102993416200887e994315c43f38aa180fe1a9a54ec07d00f21a9a54cc805101e1e0a047c745179501460478050952b2c3c5ae8b2b14de2f2a548cb3f14722c52542cb9d0c762e7a500ca01150a217a546c5cf02f21722516cd410cbe28b2542c861078a2c8c31d8b2094fb024c1568a7985421e1253ac4710932298250dc01b143529c66b5885f0f1e2c92537c3c50f1e28e4652886094d3016c0a64a618f0628143e04a0383ba280a51cc1ef187928b63118663140a017a50dc0d1141f0cfc19e82af0419282628c85110c4612a42e44a019402217a503c51908e9) (q (ReplayFast.packedGroup 6 0x3d1c43e8a1f143a25244b08f1b07493d1e18583c5058a1f341d1879d12c6252451c4c478616311a748ce9101893d1657c8837161d15f6326857c9e87074414782749e83231c4304f3f98123cc45f54f3d88023a0279dc84117a53ce60f583309e6f20dc5544f3583ca09d2799c5e50bfa2b9a798c68700ee25a43268e790d713cbe41b883316813cb641b8a729e57128c38b4f298806101418583c50d0e3bd45f54f278b9a2e5a792c5e7174d3c1e78d88df1e0e0ea2791c4a30b913c866c98ec11e3f07945ff4f1d893a172278dc30b1d820cb4460809b1e33243409c4f17880228d278ac007001616ba45fc8bf1e272f84788c83517553c3e2428b88917f00ac6e288bf1e1b2f04785c835173d3c2618583c50f9a1f441628bbf177a0e8c3a9896312ce252450b8d93147221840f18d6d17753c1e49e82749e070da473d4e93861628445058949123a257c1d283a303ae09d402981eb027202e41984e8d86160f146608c85143e28744a48a0d12c23adc7608d6b074a1944749890711ad330618583c511ba238c4868cc11ad62184328865311ae311e7608293188e2512660c30b1422282c4a4895f1d260e92551c2711b0122fe18583c50c9235ac505895f18ae0e941d1887d10fe0b1474686491ad6282c62b887f0d0e1a2443e83c50616257c1d182c5074a28444a489a90c22330460c88bf154629b446e8beb121a04e406083310b7207444a648bf917e3bfe1b48cfc9df703041984eb1906a2a0a45fc87f0d1221f416289490c22364c7608e9303ca22fa746c6870d122c3c3088e8c9d270c2c75b832d017204e2746c6491ad628444a489a906160f146608a97159e2fac4848c1902720304739c3310b7207944a64c198b5230626e2cd7d1461369e41a8b029afb100467ec83719f320d459c4ac384ea0ea2518c40114ad153e35a887b0d6606ac2a7845908ba238c155890f07f6054c0d940778d0e01da2a4c8e315862faa015c549005628c266ccb290f8a2c9a624c87110de1efc6094a31965a28c458c4ac391ae11fc45c4a4f8dce1b9445c4a31954e28c473b402b8a9200ac5e18b6b1586293c73b402b8056290a4a6c5a70b5222e2358c94d1206232c4a5898d183e02fc0218489147e33d435884dc958f1f14562c21d1d6221f252dc1df0515290e7738bde8057290c2a4802b14b52abe3d4871094b72ddc56b8a651ced00ae0158b7315a2297c73b4a57968a294e4218ba6948f0d3c5a24a3f89121d1c2db8829186d28d64218b4494570afc16482489453238c5f588d71d96122c2df447f8b4e11fc2db442d8b6e11dc38a407792d21aca015cefb00560da40338367073a01dc77d83691455090605c85ba805700ac51f8d7d0e8a28a2015cefb005609041858d41085a1a0c43c8a47146a258c77f8871077e0e94097862c948f0e74437886d0cce0fcc1528d80885b350477d8241085a28d450f8aae947b12243824a359292364c1df8eff10e110b61ce886f077e364c4a28c57148d09060f181ef048228d4437886d07d63504609803114a61c5c6d3874d14b61f1452b4241848207bc55786831a8228f47828cd9085928f60f781e316da28f43884ab38f8a2dba557c39d148f20dc6e24a3d96da3a343ae87c516e109060f78ab3048210147834a359e0a2b1c514424184821a0c3438a3c848307bc5b687a903de2db40f188371d261c42015cefb0056090443e8bf318922abc515ca35147e28a65628bf88483287c4a48d93077e21c44378d411dfe291c50f89491b260efc437878d10e235046c48eff0cce0c2c6228a1d17f228a4515824080573bec0f7802b10fa2fcc6248aaf1e05312641b8db680573bec0f7802b0d0e1a243418a3d15671d146a08ab2958b199c67c4ab399ee17ba51fc86f10da0fac6a08745182528f650f89491d6e28744b081eb03ca0c2c3088a3f080628f45598ab114f62fac2168eff10de0efc77a832c947f28fc51e8ab31dfe10b251fca1f12923adc50e896112aa0c2c308886f077e0cb41d280b9017e04e448588f901d20d3c033c837166500ae77d830b10f6287c50e8d89129231147608a3f00c2019c0158d93077e21c44378d410f1a3bfc1208a478bde33dc3a2c835148d17be41a8ba084831d1437f88291ce500ae202887b00da018450f89491d823adc1858c451446271c50e896103ca3c1c562802b10e20efc1d283a303021ad43238c4911ad00ae0f7887b143e288c4e38a2113e2255431a8d410cce09043c68cfd19ee1ecc01580310bdd33f65298bf8958b101450e8961143e2554185886f077e35041d28ac519f93c1e0f78b6d0f5228744b08a1f12aa0c2c4378837077e2ccc1d28ac583120d3a51fcefb10f6287c4a48eb706163114562840119e22abc7838d93065e0efc438886f0c6a199c51f87451e053c1e0f78f03906e3c0a782c7a914a533f6437886d07d6304c51ac837146933c641b8de8958b184477d887b143e28744b089491d6e0c2c6228cf1077e364c19683a5017202fc09c890d120e243c0d98cfd07d60fb46a08ac495d71ea44364ac583de287c4a48eb70616311451089f11e0a304c5628aeb10d93c160f781e3143e252475b830b188a00c45158a531182191c7828714958b2b14609886c99fb288c4e38ab11182191c35a4cf19df621ec50f89491d6e0c2c622887110de18d46a086671dfe) (ReplayFast.packedGroup 6 0x3c8c4bd8a7f0922160c3a484d68af70f1443087971ad6193431a8e110c220c2c6638f4706d23ccc2e680b10662009c123823f04863cbc3e287250e421fe4374808d0af6160c46d893b096d331e1e288610f2e35ac31a8e110616101420084031e66331c2e68e5d01620cb4198824704863c1c3fc4e5d811a3972577c30b14b22b3457785fd0b9a02c41e083311f57237c0f78fa993ca1e727d3cd0510f6229c7d38f078f8a3cba519c61100ea3e841e2830b06de3d245198a1f143a288c4a48a0d12c2271c61e8c451d8235ac7a381e50c9a10142018e8b1e0d28ce03a8fa10056229c3088a329f4f34147d2c837168528ce43d8d0510fe20dc5a18a33155229cc3e58ebd12923e8a75ec36f187a079476083c506160cb420184051e923dc472e8f911dea193475e89649f47100c202830b06de3d241e289c314223a2c6b5886111c619343cb8cb311ad3e8603a802b1f3a3b9a7cfc5830f8a1fca7cec89d1f313e6e1b4834e80cf0da40334f99906a2d9a7cbc8331f2b20d45d14f9392e626fa7c8c36f1a363b046044f8f8dc6247279cc5831dd90f0618583c11e713e262fc8f229f0f36847c2862c9f033e1c3154f6989461d7c7a5c7a10e1d01d603a8b0f1efe2b3c54b8a5d17822c3c1e2830b1e962ed473186851ece35ac20284031422282c50a894912e6315c4e38c3d065a3b040f28f691cdd3d2e5188ef714623d2a03acbc1161e01d47bfc36914ad3b2e38a854994061e2210aca030e2101d67c08075161e2e5c50f8f8f174e2b3c54b8a5d146a1a1c34489491d6e3b044aa89a9061610041a6821504322fac7658c190a9101d67c08a1f13162524185802b073a3e3c3418685161e2f7c5da8ba7146219845b98f7f0c5a228407f836f1f0a2f6403a85d10bc611dc5c285831f1139ae35a86b3030606cc2c08e6a9f1f2c3c5298b451d6a2f4c7c6c83f174d3e2e1858c8d132e0cc40628009026a140c3104f898e923bb27c3c1a10c613e160b580ab00593e0e43f8403080a0c2c1e18e011cde0cb27c0c02b17be2e9c518887d16e622845ec8ec78f8a3b1a7bfc685176a2e9c3418a5715e20da42f38075128a2fec1a6883f043a2f4a6cac7f30ff20a6417440758cc236542e6862d016205ac055814d065a01d41df8bf910e538061858e009efb2ccc4218b669e6b3cd41d44f7b8f5221ca700c3c31c011ae60d98e5d0d713de64218ab89a370c2c1e18d1a810f023404480870d76043c47f89c29e771f1479d4ed19cba3b427bbc3c710c20a4c1d14f758f9e25ba7b8c40508062faa015c02b117e3dc27b9c9690ab2136a0f6c79b03d93a961888ea49ee300ac5954f6f90fe100c202886310be1acc03b83c70a52302a7aec5fb1e453d5e298859c954f2a9c00a8019002e26f27a2cb2b117f20d458f402b80563c4a280c5010c31153e2b787e6805722fc0158f451eae153a6fdc6491bf5153e45f802b0a9e3d165838b051ece10047a2454f917e0c2c01583c50a9e2eb47ae8f6f128a253c4af8c57142e0e9443f86151ad53dbe7ae8bc11ee22e3c18583c5065a02c47b78d6b0c6a36845cf4f71975a18fc6b58f6f9416315c43f8f6d906a39a22a7c8bf0056153c7b38bb51ece3dae41a8b9c8a9f10042a78f6b129e285c6b5863b1ce93dae2a784030802101418583c5188a364c760832d03ca3dac31d86851ad6282c50a897318ae271c7b68f4901661a147458f2d0a3d3db66b58a15138e282c62b8f2d1cdf3a2c03b86b511c605747374f6b880239d22a7c403080210141ff830b078a216c1ce8bb50c7635ac5088a0b142a25244b98c57138e31146c98ec1065a079454b8acf0a9e3da67a480b30a3f1a1403b86b317d6302445c851f0b5618622a7cb73168a2b3c54b868515e20de42a74f678c761a146b58cd510fd3d960c480a1027122fe45f8f129ec720dc5a44f098dc61cec3804c5383163c6a4dcc2c304e922fe45f86110056314c5838f5d11ca0da44dc48e595822934544830b078a2f047b08a11141625244af8c57065a0e9443e887f190a055c04d8f09031a23927b0c30b078a35ac430852f188e19540ad8165074a3d7e196894912c53d7620089b9967a20dc5e0494786160f146b588610a5e251c32a816102ca381c64a810e8cab195446089b8928f07ac7608299128e0942629c02b1b8a314c7ac4f5b802e26c27accb03106a2c3a629cc531eaf0da47a64f558662026c0624f51802e272a7a6ccfd14ad314e308830b078a3bdc7a58c531e8f3bdc18583c51ad621843268c47000621fc50f8a1d144625244b089c7188a364c1d283a303ca3a2c636c8df1e99000e6368cb31ea61a241e28861188e35ac3268ef706163d1c4608003006a29cc486834f0272254c4b083a498db31b47a88f53906a2ae27a8cef71e8e3d3e4218a829def0c2c1e28ef69e97184418583c518a6184418583c51ad621843268c47159e3d2c7a74f4d9e3624f47a64f4b94ba3d2a629ca11141625244af8c571b263b0419683a5074621f443f81e501360b143448c529e9f21fc50f8a1d129225846228d93074a0e8c46b81e51e3624d47a6c06d04e93d2e54b8f469def38445088a0b1292257c77b4f499c2232947034ea78d0e1a2418583c51e8e2844505894912be315c19683a5074621f40598ea69e8f1a1c344830b078a35ac430864d188e302446f8beb13ca)))) (q (q (ReplayFast.packedGroup 6 0x2b04526830b143e28744a48a0d12c235ac43083a507463ddc31f86510ca61e343c78271175a230446f8bbb121a24f460187890a220f040f18331017216cc09c891d00da29ce0eb827491cb3c0c53985b111ca2ad63088f6c95630c2c31a86151b420e940588f5e94e716c41e28ac1149a2a24185887f143e28744a48a0d12c235ac4308f77074a0e8c3c687950f1e056c32a88db11be015c5dd88d7026a185c479893d132a24740eb8275116e01c43748bbd0e9a1c440f18c3d06de3e2a033c8df127a0f14185806694d70f144a2894f18ae285c43d8d6b10c21f2c32886530f2e3a72533c0750006100473d4a418f2a1fca519c89d16d52426642887d03ca063416288ba8007000c6d38074848b14cc3184087941a254a001cfa1078a01d4185802b000609147b38087114e2d943248d6b1422282c4aa895f18ae0e9443f8c8510fa06345198ab11221021e7b383c50616021c48486890d0e37443248d6b1422282c4aa8c5710fa28cc7a98910946700d401b83531e5924461858a0b12be0e8c16283a514222524542807311ba2fac49e890d1d2616a44a6813903ca3bea484c3c5061621fc50f8a1d144625245068961138e2a146b58e1110c20e941d18f77146619343248dfb0f1a09c446d8b9511e61e3c5c88c030f1214441e081e31ea90f0638887150ec6129a043cf67078a0c2c1e0887f010e192413986b9994a35aa043c36f010e0c2c7a48f6714822a0475343c186de021c1858f49078a287c50e8949141a25845428c3d1d8235ac1d283a303ca19346364245848a33c2139c36f1a21091620088a7048a0f0435c8e811e6e3cb420086851f4a0c2c1e28d6b142225245428a0b12be26a43438403080a3dc44738909122202e406081390752299c139894d117a247423385b694cf0c2c6b583c5080a0304343840311ba24545088949150a28544e38ed092232a1473946b98c923a021e0c3c506160dbc04383c11502192405f8d6b0a3f32941964087956a192405f808687830c2c1b78f490d0a0f141e08d6b1422282c4a4895f187a0cb4760891087830c2c1b78f4910f21a1c32686490d5a29045338b94848b147c53984011e5a1ae450a89c71416315c43d8a111292100c2028245078239bc2008649166e2e543e288411725091635c8a15138e28cc5058c5710f60c2c1e28a1112922a144c589a914d63cf455b805501820cc4123824503ca07bc55e8c3f00ee3dc261fc9a912f2253448e8edf0b792af67b985b9129a3dc255bc30b078a25245428403080a3cc46b986b494d7193c5354a738d7228544e38a331416315c508894908023b047968a7294672ad43248a3294e70f141858949065a2a147c1887b080610147378a6b8c9a192474e87cb17291ae62018405078a35ac70888610c9a19245208ab515022e543cb8e9d11821f2c48a887b1446271c35c451f880610141e2830b06de3d245358a11141628544a4895f12e6315c4e38a85187a0cb4760887b03ca02fc0598ab515022e543e58f711d3a3bd4321851e94d70c2c1b78f4908060f146b588610c9a192431d8a41156a2a045ca87971d3a237c3e5893d10f6287c50e894912c2019e61e8c531e69000e7d083c500ea0c2c2d8800300ce1a143448cf114d629cc77b8f471422282c4a4895f065a2adc1d24a7386d23df2535c68506de3d1c185836f1e921a141e28a1112922a145588a7b1d4d019e6788f6710fe287450680671e8d289e3e784b51b0632da002c4a30b9d000e03a8fa1005600147b686890d0a229c1e2830b144e35f42488a6b06d2000c77b8a11141625244aa895f065a0d3c1d2809b01d231cc7b24a6b8d0e1a2434283c5061629ac5398abd1ad62844505894912be315c1d283a310fa1f3403988dd127a2434577813900a6055c13a81e506612bbe003809b078209d255ecf3314fe0f1418586350d5a17340588f0710fa287c510894913e20cb419882430ff12a1e17387970fe92a160128027066129fe39f8f2e94e73d3c5394a6b9ef22aa2513c6890d0a229c1e2830b06de3d242488a2700062844505894912be0cb461e8ec1074a0e8c05981e50272243461f8c5710fa1f3413a4a2786de0c2c7a483c50802289c6b58a11141625244af832d187a3b040f28f2d0d0a3d4c7944a2790f20c2c1b78f4901fe1a1c34183c50c6a193435786ad192e289c5338f871505299e7b88e9d1f220b9c3cb894b13e21fda513cf87157124460f28f28892320d45d240059f420f1403a830b00560e740028491144e299c50f8a1d144625545068961138e35ac7088a010c9a18ec3cb8a49157a235c4838911074a3d9441b8f9b16752446326863b157a29246048911150e101420186b894cf289c43d87c51a0a3cbc03a4a33811a022435b4a27805601d47d08005114e2ecc7b3857b88023e92248c8a7078a0c2c1b784910af6287c50e8949141a0cb46b580b10c6a3684542457b90fe341443d87cb1e5a100c202830b06de3d247d1894919663b0472e857b0c7635ac6ab86b28af72af475e449186160dbc7a483c5152629645668bb30c763d9c6b58405080628445058a15129225cc62b89c7065a30f476080b303ca147a002c0750056229c2d88fa1078a28cc7d38a1f143a28844a4898b1a7228344f88d6b1c22218431a864d15de1e5c3c7857b0072289c5338005006629ac54588db0bfa) (ReplayFast.packedGroup 6 0x2b3c54b8a5d078a0c2c3558d6b10c23d843ca8653198225145b9832d04e602c457881c51b3206340c883a5174e258c1288955148d36661e2830b1d1a3c6c6cc8e1499830f14185895f18ae0e9470a8c85031a3302753c78f0fe52a8e1d18aa310f9325e1b78c969d3317845d3447988f2239a749cb971b0f09cc64bcba70bda2bc223ccacf152e29741e285f30bee2e14578874901663e4445e87950afe11e44308d871dd9314e46f8fa8952b0714128492780620f14185802b0d562f64518887f143e28744968949141a25846b5886119e60e8c1d2878d0f2a3dfc0ad830b078a2a141ce8c3d065a078c0f28acf152a302446b88c1133624d447a871104ea1cd4036807105ca314c1608f1b0b0a093c31f8043192d00ce49380331d7d3a266b58cf31d03194c3288e9c9cf7190c3228e9c9ce718fc5cb4d83941625cc30c4d7b92ce285a64bc135026203123a2c32d0162325c6b5425186f23a22018c02b00621d141288b109a9b16ec69ac8cb12e92a960e286da84a32bf444d82508e8b00c401587451549342e2f58b66954b2dc477f883316de1f1441b8de916663acc6db47458e8a2a945ed4ad189c211bc2544ac797d63dc46294ac38cae1732480c749017e0dbc75b8f91036a15fc2428cf512023bb2552c83710662d1c5ea840106d22b1a3a2c8a91a821d141124a2f8db61b842b180da93fb31742dd402f9a8200ba018c03115fa00c4588802b114609465178aa5044b3a0c338825080632dcc1128d4d17b22f7c028802b00621a0c52f8ad1174e360c4fe8b971a162f2c5c2848906161d245d38acf152e2b4452f8a5d0d0639cc5da868d0b4a3b1c3458d351296251460f895f18ae246c6bd8ee91c2a21f4373879317d63a7449b83c302622b0a69ac1ef159e2a5c52e830b065e34d405f8beb1ee22bc462981c50bda15d436f4d3583de0c2c7608eb7065e302405c8d7b149e341e60f891893fb19ac2f089fd1a0e1b6c36b8d350b9207140168539003a12a2739c65b1d0539be4f887f29cd707bc1264e4f811a022c3fc4e15880631de3e6887c93fb17844fe8d07180f1ef463b4031805601445d38d83170a342c5e581ef0e922b3c54b8a5d1d322e5c0188a1f1b1225246bd8c07186d360e1b7836915e224945a24d6782e21b824fec66b1d8500c61ce887b1e76393a017c6ef13fa00bc0188f050e29301e37286e7180d34d633585cc924b07142f68d34844b2dcc6a6802b044a1a0c52f8ad117be24945d34d0b95a2297c4fe49258bd2341c128ce831c360fac6d7424b84a2093415d82ea844b35345ec8bdf09a20c2c015839d1ace297c5688af1038a18041258a1f14423624496894913e22e9c74c8b970ff62ed42d2822512391fee32d86910db5092e5688a5f10fe21ec72783ff0f860de422c845d07da303c1668a7c844b27f457881c5159e2a5c5688a5f14ba0c2c3558bcb011e07bc37286e30dce35ec603836706d2360c3fd8c0911ae234c492899b116e011c05c8d0b06620b8c1df824b08b208941ff80710b0a314a3fdc28d05ce1e4c6d787fb0aea1b826c1c30b07863bea603c30b1d823adc1978c0711ad35ee24587911dd127f662183ed13f9359e185836f1ace35ec43f4d6786de0c2c6b3887b1af7287c4a48e99172e02fc139832f077e07bc6218bca9acf100479d8b449a9b35340154909874a24241d14d578ff20efc17184549a9b2f7c4518b7298a71f341728c529a2333cc56b88d70c9a1e5442f4ad78c9e22fe1e48862805700ac45f8ad699e70f1c678c79710c10b2664e878f1a9a30d215fc2bf0592093a663c3c710c131ce127824d052a0baa629cd7b10f92b5e0158b2a957b08747334a6f8dd6085c39042158f521d3c10a878494cf11c4532c533095124467c285d0805700ac0018b1318a62f8448883691ec5298e6ab86b692232c4c5f08911179e29bc533491197c20f14531894b129e263450b8d6b10c218d45e2864917361e3456b8a6512222bd42fe8c970b92032c06a849d094a272402f81ff108e1c42488cbc50c922c4c6798635178a19245cd891114cf2f744538b769223172479189110e922e22531cbe1178a31cc5cd86491ad628544e38a1106160f1458982731d6e30f40f18ad5153e298c5338cc716ee2af44538bdc998f26a4185832d01723adc56a8a9f14c616dc48e847708ce1c4c79087631e1d299e58986491ad628444d48eb71d820f141858a15138e25541398b77114e2f745338baa98e72c4c5f08c3d03c631cc0288b7717c230f40f183c506160cb40588c73171216c45e288a717ba160c3a48cf3178a325c2e78d6b142228544c589c712221aec57a81ab072204b264bc6350b9931ce3b18d6698a7000c0158be318a622745bb4c6d91aa236a629c00317c12ade70a8ab6987f160429687f2957b079476e8e970b02243c35d818703652ade38a8711100a1d7c5f484a6956b16942db4a6795ea2b5454f8a631a8639ac35a86b3171206ac2c085f1118224540d98185069e2d241bc80f5024e02c41978edd0b7128ce2f185c8922311dc2518f39171123962f385cc80eb19842e64003805601d400188e5114e2daa472c003005601d45198bc3078a2c1c5608a8906162efc53388e5171e2adc43f8c8510fa2af4505895f074a063455a8910957b1f0c1e288610f1a1e3c5dd87851dae085255bcb8f078a)) (q (ReplayFast.packedGroup 6 0x1b9c18689a080c71e3c37187370f8a0b2443e887b0326249c031871f199e34dc4ed8d39005214ac4e78a0d13de30d44308e4f0fe61fd40b3829b11be235c4b4894312da238c1748cd1079e2a5c2008f2c80c71f14164887d124e21ec39b86e30f1e00e403185570b0a27bc4f68d891a72283461a86fd189a327442f886108c614ac0b3829b0fd60d2c4c084b6869714ac0e78979117212342d4891d159e0d2c79b47eb80721faa2c2c7c5059221ec2ab8063007221f449381930e6e1b8c3c78e4f0fe6238c4618999130a276437e8c1f1426217c29386ad0b0927662ab8463096d0b263e287370dc61e3c50f8a1d1442362469c8a0d13e230d437e8c4d193a0b2442f88611c9e1fd414d852b0576059c46c40638f8a1cdc371878f00c621ec50f8a211b1227c471886fc80c7018c4a3cab9106a2b3a031c6830f8a1cdc3c789d90fe6251c2ba8583189a29345228c1f1426217c52e8635147617ac03149d980721f1439b86e30f1e27bc4f689eb1b12283462b8c350dfa313442f886110fa0a6c2438167124e1fae60487ea937717842e4494780721f1439b86e30f1e1fcc3fa857f09a61bf44e68c1f18ae284c43e885f10c2249c3f58167052e3022493c7c50e6e1e3c16382bd193a27643fa490f97f6246c1a7834d0dd203940738bee92130f1431f88bb865a31742dc47ed870632fa07cc19d01f11fae2ab86ed83262faa347c34f058e0d422bdc0b3061e0cb2280c5cd0b9e05ec63f44799cb230ca162c04b09f10b06384870b0a89091e24f8a328487005c00c803c847f071409641d58d222e9a0e9c68b196d01ae2c98ce480d3166437040658b4a186a030c2fd104500d60188f588067074c0fa4031806200ac23c803300c235f477f806900ca32cc1e2830b00d600d40328d6b0ca633cc6598651118226ec1e2863f00d60c2c355868f031a06441d2896312aa0d3c67e406b80de01ac038868b1d190196659806500d301a44198ac880d31cfc3e28e391c9d01961e2830b0d56019403480359422282c4a4895512be315c61e8ec107460e9470a81e5031a09d449e8073006a0d3c7964069878a35ac7b08a2515022ac454140658d16321466a8f6080c722a436b4061806615ec5668a591526018449383c50616018c1e2830b1ad621843288653188e237c60489e50f3a28e44a2895f18ae0e8c1d2887d190a06341628bea80c3249c5668a93078a0c2c355806100c72844505894912be315c61e8ec1121101865ca8acd14b20f146b58f6115622e92019c3c506161aac487803310fe287c50e89a9129234e45068961150a35ac4308cf307460e943ca878f02b6018446088df1812235c034890d127a266c1b48f2d00c618fc03281d504ea3a5c03687cd0582247409c800901721bb439f8725158e161426985ba83ab25240f281d7066216cc48e406580de01c4577813880c70da4796815b00c2235c69c830b0d563cbc32a873f0f8a29bc0ea406180c2018c0328f371d6a20cc547406992920c2c1e2832d013630f40f2815b150a255446f893d04ea01b403482c11e363c847338617123a1ba47974033921e00cc5058c5710f61f142008f2e8067100c20083c5061635ac4308cf30f2a3cb46538f370066191473d88df11ae1f2c49e887b14fe3cbc50f8a1d1a72258453782750752075609a8617116e019e374891c806710041e288611e6e329c796879519e635ac0198403080a019c3298e8114d6230446f890d127a1f2c43d8a2113e228744b08a1f1a720c2c53f8f2f14de09d41d4813901720cc411f82430e4a152c3fc40679e6e329c796830b0d5619540b2815b14fe3cbc3e2887b143e28744a48d3912c20cc453783a91176090c11f82470f9621ec50f8a211a7227c43fc854b0e4a3cba019c403080210141e2830b1e5a329c79b80331422282c4a4895f12e6315c61e832d1d8221ec0f287cb17d624dc13a83a902ae026c6048ef51172190c55d850080670f1443087951ad618d46798401194e3cb4201830b00663a743e5887b143e28744a48961065a019c058863f1ba23684756403388061004202830b1c02056c4a58945125e257c62b83a910f61f143e587ed0fd6075413a893d127200cc03941d583ca0754124490f878a0c2c52c8acd0af621fc50f8a1d141a25846b588611eee0e94487892786d23e92487c15b0a5e237c4f2894914721e72480c2ab012511e6018802b124e2f645238901192e11e2480c901159e2a5c52e83c506163254512447992022b3c54b8a5d078a0c2c4878a11141625244af8c57198230f419683a51c2a32145cb81e5031a11e45f5490f92022b3c54b8a5d078a0c2c3558f61198225146c349019202325c4a34901880610145678a9714ba1aac3458f7111c62e9c48785e90bda17845c28af1172e24046528e88928f0f141858947192b28444a48e991d25251e2028acf14ba0f1418586ab1ad621846798795128e194c4608ba7122a17a42f681b5170a2bc405f8273192a33d24a3cacf14ba1aac5cb85f30bee2e1457887490086251a523cf7f14622f645678a9714ba0f141858a470d161a345128a11141625244af8c57187a3b041d18e1503ca22ea512c68d0d160f141858d6b19e618543218645074a30244b38beb144a3852523cbd9159e2a5c52e83c506162ed45238a1114162524660832d172e02c45614a4797b2) (q (ReplayFast.packedGroup 6 0x3f764538eaa9dd31b8c7ee4c5986d207bc7748c591b25404e0ee820c991f323c27a501185121e126ffc9a7139e37fa807c01b01c140361c385fb01ae38a2542c78f150937fe6ff85b6a0170c241a8500987063252644c35119120932803cd5b10f94016324885ea00731fc56484faa0031b8c3904fff8f26235a7fec26f04da076c1084ffb88e6132253ac49d14e93fe600d814c9fef194c4314ff58ca212142db4ff38c32217c27f878d0f051bc6378848e9fe308041a04cdf943e28744d48a0d19be16da7f7cca31d8d3fb60f1824c9fd703741a04fe98a3218aa7f3c1af0d693f960a583ba9fc7266c2c34d8f8f1e363a7f0c73d1a493f7e0a5863094b3160c24487f314b21bf27eec6491fb712246c74fd986160dbc4ff4fd788ee1c3a7eac12d025602a407e4cdf88ee337c42f4fd381ae17327e8c70110560cba7e7c4fb159213f27e6c7ab09361e0c2b784749f97103c7e4816b17e93f261b9833c9f8f0bfc40f4f8b8ea23e2a7e2c3ed17f13f0e1ef83b494cb2fa45324fc182f2168c7dfc01d01b93ef614487889f6f0cfc19d81771f6d3eee19d83dd87b60f7402f4fb9867e0cec388871302ee15047dbc2b300bd3ed62c28710981b1dec1588c0d1b753ece14383b505be1e1215ec2bd18ed3ec642f88630f2a0f2446b4faf876e0ef40bd82a500bd3eb61c4838b00993ea62f285c89f4f150c0bd805e959716ac56546719f4e19c46d78ca907c221ba7d3c87110da0f8c6544fa597f20fc44384fa38ba21c341a04a259b12252451287009f43166c2f986d69a3f1e6468f4aab914e2aac22c81b700bd2aae45382fd08ad15de2be86b30d6a15dc0af8c0a93e72aac00b8015003227ca7cdc8a105fe209a7c8c65719493e2e3ab87c09f07166c45586e09eff00a40138704994f329c3164f7d82ee00b27bccba3157a2d427b9c4e90b4530e62448c04801f003c61c4993801e264a23cc00f08f1311e0078c468487003c1214c07801e301a64bc00f192d386e0078e1a9d0f003c7434585801e1612619c00f1865140600785009893003c6244e77801e39da77cc00f1df1394e0078e529d07003c7414e4d801e393272fc00f1cbd01ee007807a953b003c54e4e4b801e392a516c00f145901e60078078807b003c01e407d801e01f201fc00f007d010600780408123003c0484db1801e36c2499c00f126536be0078dae9b77003c6dd4e1d801e38726d6c00f1b5932a60078ca898e3003c6384cf7801e33da631c00f18c51eee00787ba9827003c6094c31801e30c260ac00f1829017e007805e981f003c6074bf9801e2fe2608c00f18213d8e0bd816f07712a161b48a849ec3150425441258bf604927afc5330a353d56152878892e325c444e89ca8b8705e433c85c70b8613d27a9c2a305153d3e15183409e9305c422d497187d225c44374f4782ea0722376c16f029d15362a686ec9e7b05e479dc33d06820e241064971801e25c45fc89f707e2272c1c2889d10e23ce60bc833c844b003c11244638916120c2314a2b843628ac39042259146089279bc1e9061a0cba79ac0bf13f93cc62ff8e8e9e5f1dac42c46b98d7230f2796c7e11b31317e0218eed1dea1362400c8010db927f63a3848918be27f2787c0431e1d3ca61e680bb06653c7e03180209033116422a8819115927f60f789fd105630da78dc47d0dca1c02787c4b309b13c1e2b788909e0b18ac781c5710f05061e0c2818710fd3bfe05f8ec69df70dd419f4ef7862616a44d04ef58a96162276fc6bb0a9a161a76ec47b17fd3b5e1ef83409da318fc4314ec78b4a18fc2dc4ec38b061fe2760c6491ad53afe2f385ce9d7b176427a4eb58aae1c7a759c2df08613a660f58f1e9d27065c07e46b1817e1ac247dc10d11f60d42747c8a70ed221624fec1ef0e8e27f2699c51f10c10646204834f032221fa678c3cb19e1039e20480e7069d297e4508d32847f1a1443f861b07fe04bc1db40138ca2217a008c603047d003e0098011001e27e441a8a5e886b0cfc21a834092131694484496b887a1b6a1e7c8c112d60f3a746c1490c59242605f89089d130f641da4e8187a60ed273dc2d3012538262028e089bdf37bc3fc4e39845a105c1b24e318efe0ee26ccc2870f091bc6506885f134e268437885b69b0f0cbc37d85be9afb069c0d083b89ae33a5c48f81f29a6f1b8c10e8e6712a6255c4e7892f131a277c37e824f09ba1c843c682e30aea35c2683c6e50dce22da358c1ef0d620cba4fec489186e0cbc41489fc935b26b42df4ce58102132266dc7c51b85214e36e88530db1333e4e08a0d10bd3306245848317fd32fe48d8a0a994f15a43184ca58bc2173264bc7ad0f56017a64ac0d7067931fe3b484fc988f0fbc1f8805e987321bc43683ef07e230e2619c86f10da1c440bd8cda97fb256c417499393261984438886d07c20f8c2a0805e972b16947474aef828618c2566c59b09f52b2623784ce958f166c3704ab182de0eea549c3b7077a0a941fe4a8f876e0a941de4a8586121cdc3718cd1043a273461d8bfb0e420d44206c34d031e103253fc1950db129ae103871094b3273c4f64a479b12252437f8a2590560caa504cac30cae3e143168a090c6127660cd81c692f31484246496d89121694493cd070df9161610387ad0f560cec19f817700bd118e0f48bfc86970f2c3cd88608593) (ReplayFast.packedGroup 6 0x3f4a88ec20306853fce50689971fe5446e06b8ebe9d2b04c474a511985b608ca88bc3f709ed445602b89e70f3d109e3a79090884b10942138da4a2270f1480c8d7b0749444643883ed180d443e0278264a21b0bcc132510b8a321e0a884c40f076d441e06d86e0a20b0b444115103802a00644e45101904a20741568300a1ff248446d50fd8a32426a87dc019002a005c4fc4ef589b23bd426e50f9809a13ea182c26d04d60aa418250f780be12942e450f580b605c406d86d8a1e728346ee50f18552024a877c5f721461732876c2091f6e1c52875c4c10bbd423634b908ca1d30e340e281269937326c35b50e7859e024a7b1c543113a3d8c22d817500be439615383b49ec7150c156805f1ec60b343d18092a1c70e3c22b845905f205d402f50e181a60cf286fc63f0c3d43761f383e500bd3ea66d08fa902ee150402f50db8c5a18ac0a1851100bd43661f08e1893b31b844ec86d697ff0eac1d38315062e0f241e38bfea1af07ec38950d58cda3872869c1f90675434644e8e86a19f1e3469250cd850a005a865c8931d0d205e40b86daa1930eec0cf814ea18f0f5c1ea805ea18b0f8c1f0805e872f0cec1cb83408ce3227c33850c384fa0ed2860cbf910e542fe3eb87d900293f165e08637176935066a08fc4981b35046064aab9a822aaa7d3cd411f4d3eb66a08fac9f5f35047d74fb79a823eda7ddcd411f7519c66a086709f7335047dc42259a820892007cd41001d264e6a0899288f3350423c4c479a82311a603cd41180d325e6a08c969c37350470d4e879a823a1a2c2cd410b0930ce6a08c328a0335042804c499a823122729cd411ca53a0e6a08e829c9b35047264e5f9a82397a725cd411c95005e6a08016802b350400a40199a8200626d8cd411b6124ce6a089329b5f35046d74dbb9a8236ea70ecd411c3932a66a08ca898e335046384cf79a8233da631cd4118c51eee6a087ba982735046094c319a8230c2026cd410099013e6a0804e80bf350402f4c0f9a82303a5fccd4117f130466a08c10a17b0a7c1e746ed87760ed40cf86eca177169c2d48beea1733504331865f00bd42de0b98c94a163035c85850b5855e08427a8cd4100323d426cfcd410d421a8c6cf4fb59a82081c7da50b38db61b7c29d80da87bb35041ee50b19a82325419f8479055e05ec1fc50af81a60e0c19e50ad9a822fe43c250ab9a820f8c1f083af00be304c288862e90031ffc4004f5b9a8200647ad50a99b7e1fca70fc1a71c3d0f461b4821d0e761b8c0f78701139a275c61d8bfb119a253c8008723069a0d44515824906560cbc2ac818f052e058c47183d0a14f007400d84ad00ba0842852c5cd0ba217cc25450a39a8219a4336805ea143220484fcd3b2001427632f8630a1371e243c182d9051542666a08017002a00644d1509791161e0a84ac2d70515424e6a086650cce311c70d4fa59a823e944364e779a82227473b47b39a821ecc6de8c32a12335042518f230e1e1c4c54685430562017a847c21d0e821c8a797c38f114e3cba2b3c56708e6146a846cd410a22017c32e908b827a18b2844c1fb1ca1421e36d86dd0bd2036a824c19d2091421636d88150db1420e319908187661e2283fc171038d41f616f82d70f0941ee31f885ea0f3050c1dd507785021e127e6c76d1f99414e0d39052a0eb071436f460980961822839c76d104d41c61099000a0df068c0574ccf904a207c2ba878d199e1aca801d0031a820984026506d872638a27abc55f1ead41ae50e8bf2a0d310041888352a0cf036c36b506580562c5a831c063165141861508300a0bf350436381c31c3a208a051c0a3026d41763c68c8aa0b708ac13550598802415e4d08a1d110541566a085190a22050c0a5805f181a01ea829c693154d41466a087690b3617fc74786d707220e3c0268c7f09f611bc2d04cbf8ed217fc2794b31962e0c4458a4afb997e217a556cb5b16ae2bec5ac8aad166229dc5424a9195222be2827c1a308514136319862b02de0532825c0590d014126056814c9af31d0c2448d7895bf2d3c05f8ade8487350400a82429b1b1b8c6c64dfb9bf62e3c31f8baca08f03bc070812c9803169c0f48c00a08b157c2988302a0870fdc319862b02de14fc340504182ee0ff281fcd41002e006400a89e8a07b133c81dc4f909f614e42564fdb809609ba7e6c04b04d93be616e8ee99a823be2767cdfb10bd296639c8a58806308ec0184e498e723ba2358c36f0d6100d643b803480070c64001467b9a8205ac02f46778cee016c33d4a598dc63f6a3a3c74314b100c643b80308d631d1c3584463804e118a01ac31900692ade3d08ab6800721dc0014d73806e3b3a283c5071f9924261858908811302246b94e398ae239220f6c73b03d91536046854c92f30ddc71c446588ca25e281cc8311e2129ce1498a7294b70b5452d4ffb8ace3fea7a9c1dd1ea503e605680f88ac313e42b084fca06f350400b8015003226da6d2cd411b4940d606580ae992735046494ef9802e3be2819c905135d40c61ec8870a05f128c2e8502d87fe21f2815c4011ccd36b600d82011b5940a64e38d42a04f1a1431d86b2a04b280c1da50238e521e12016c01b005931f60218c7d1a8d40862f884fca03f280c3c24d33878a34ca80ec0bf06d60cb280dc687196d40661e28860a02f081c80ac3810675))))) (q (q (q (ReplayFast.packedGroup 6 0x9141af81a70c46457c1aa8be9075f15c400c4355848a0d7c311915f034e0ebc85c8a0f0cc2171c32b8625228214fc25484eb09ce106c20e86a7086610bc54e8e2f0ae21e1c0578f5305420d541ae8d5504ca456220ec88f1459106e0d38a0f083638e4353441b834e222444786a100c2109421443af8b42007c71c801886bf4504122853f15a20ebc27484eb09ce467432b86630b8e198485c849508360d7c21c90b9083a456a21cc41d106e10e220ec08100fe10746a58efc887322b421c82df085e283c4e580151c5e145c3b9863305f20ddc82481291b9e3d5422f4a0f84fe38fc00b4439a0fa413a1afd0b90cc2195c3b487550eda211421c87d90fae0d7c20c9099002e283c015435fa20a107413f835f03fa222e0158b4a887338b477e841d220a105c0308ad3213210e419e802a883b068c8b6441b848a0ebc8ce8495217219842e384e70a7e2b4431a84770e6a45bc445841d0836468c3ac91a10fc6005c8cf51a3a09e1f8c8b5c017154d413e7168efd154d222e41e90b91116413a84bc3c51631413e77e909720fa189c214904f22d546867168efd233f40fc00a9037004226cc6c7c6e31b1d46761fb85a1003a11e28b7c245075e139c29f8ad10faa2fa425685c7217238b477e916f2337225c030516f884a41f4214904f22db067c8b5c0af00f12af64aa8b5d161e2f4c55e8b44875f14fc2578a670952198c319801d075d450641d82452282069c311915f108610ca8a0c2450a7e2b448a084e91086177c0d1915ba0fa10ca8a0c53f095e299c33185c1111944fe86e833ca20b10bc458908185be44126b3c8a700c127260418432911b177c824863288f318cc0b783af833e0532122d16d08f20914385907d139212748b784a3094a22341d7919300fa2a9c3ae874d01b61f9c3c2828100be211c89f884d0d4e359c2e643af911a41f461190db0c5a01f414083af0f0a0ad44048d4b8e521f9a446c88d21b627a6140888b0f092726122907d08f245b44f481a7232627243b18497139527264f481a7048a41f44e4916d231e1e0c2b880191a962a9a4f4c24520fa1c2c23c916d1fd2308c315916b00fa14441e08f50939322348ad49a387ba0d02122c479134621cc1f083e3075e091402f49a3a33a268c8b78479233641f48c9916d210212544d9807d139227a48a087690eb200840319036a103299c8408630a33b45bc23c919b20fa10543508da4950b2a145ee519ba2de11e48b68fe91846436c315828114ce456c3c2807b00fa29a47a8515ba2da11e46118fe9082a27da4d1c47922da0fdc8ad8fdf0c56268c3c1888f0ae20064255807d139629a63b487590fcd268e16f8be900f511e6534919b093a45b48b7907d0e16129423c8e39134610cc41b8aa7802a272a4d1d19b22de29a48b6870b093a12944468479a0fa0ffc316862b1c8204bc0a68517134601640b6909510e61e144f487c3111610bc21989c908f22a9c8a98961143a21f26a5c75d1a95466e534907d22da466c0d38e39003246543b181a7002a00644e5519b94d241f48b68fe9232a1d8c8b589cb1c83390400a5195a31e46542534a69a0fa45b4534916f2332466c00a8ca70ae2455c8cb8a64a33741f48b68a6922de466c219919d092a01f441b8f50a33b299c318814d00b2426a8cdd16d14d245bc446919894cb29943c151998c5618b45339157232f13a42e6517597962f845ef917517a529a61fb915b22be29a471c862a94d30fdc5348630a32b017484d5193802a15a47ef4d55a1ba355223cc37308f20cea8c8c30b2225458e5ae8be122c62c3a4b5c43f12d5463e2998471094d46365af8be3162200c45964f7996723de4581518ba1ba0d028c4cb5d16560c2c1d2518796a200d458f51859162208c3b84d3d9a7a220a65ec30b12be32f2507c373141d460e35f86c1104546061c3833ca2ff139c29c859c841f083c15a4a698032005453484aca2fb2284411517b82da41228abc0ab22ad45e665e8967105d45de05680f922ae04b28bac06317b145ce2738539095d45c60fe82b4a2df069c8b54283850607828b6cf0520fa005c0d3907d002e45ae0cf862ca2d300ac5ae516790fa2e948b2c7c51745458e0188b2aa2c3258465e515f85be1e0a8aec8ab1045456e0d3819f0c5d45668ac802b16bd45660158b6116ae2d640318b5aa2af05ac0a64f038ad23c0a8aac1f903c1454e1858cbc98b30f1462c4f058a2e3c128a8cc6310e5453e86e90d386e60cea569c43f0876208a1afc1e106be211254dc38921a50f465e68a9b15a62f545888b47165a0c241e84a8595aa2a7c5898bcf17ae2cbc5428b48a29b0be415a514b90e621b41ec88b2a2930cec1a0838701b9451e2998fbca28b0c241a651438a72129a8a0c07d1ea13b960a181770775243e487891b080e3b9289fc143106a18b434f913d802a3d4278fcf1f136544ee02f85111c9544e63c287a51c3a41e61ee9078a26f067405680fca26b2f5431f8bb0a267016c02e83faa0eb22ac83a513187020d0a881c017220501a64558068a25f0bcc896c41708b944ae17f875704d9300661b8c190b7e30042db4aeb8cc22baa894c823103a0b3415087610601449e2d28b9ca24b124c27b853108e9438602f90dd21c1416e0fc905aa24714fc86e4ce78b36339a213c5f3084d0c5e18b891aa24307ec617511f8bce) (ReplayFast.packedGroup 6 0x139c23c84770e6a225c3518b5d1796367c5ef8bd317b2468c3f286e30f1e18d488286fd0b9a272c60f80d1142640645954e658fca39928d6c22703c1225e2d084ad07ee016c02e889684b3107c7a791a104b245d20e5c1f703c104960928129071a072a8d5c07f0fce413a8d4c62b0a2e17348cc8d4b00fe1f9a12cc41f1e9e468423b873504b218d48d151a784f61e128d2c14700f1468e5e58bdf17a6363c5ec425b8f1e406212cc62d0c563d3c8d0841f0ee213a4821849f041e17348cc8d4b0cf602ac0ca878100f207dc44281e104b6096422e8b72a3431d6c717919f14ce12a44478783213a016c3f081a107e93d3e20f8773233e46842e390b910721dcc8b187290f0a0a947a751a1883e1de43b984e9233e20fc24f91a11072458c2e680d101b21ca454e8efd00bd468620f87790ee613a48cf849f0b9a1ca46a5519f9c5e168425683f700ba1e247c090cd21354676101833aa33722bc36e8195038d45b659f806316853d565b78b6d16ea3d1e0318b7099cb40645914bf78d2e1a4c00b488b988e222a448cabd143d107e107889116e62fdc29f8f730b4242e41aa8ad10952107c17e875522d243746728f47100a116c675845703360dcc7aa4f47a2d23bf403c8d5505461e12672c53f21ba168485c82fd06aa083c672880508b6115c1c18f4699cb14fc2d090b90b8e1e14151918a97ef2dcc4488bf71f0214441fb8a67083e13a467288090f0245bc8b4916d0b9945be0de8f82a2db036406890dd00be45c403c4ce597ee3e0453384e90a22107c1fb8891209e18b42e6869722d203640688ce497ef2fdc20f876d00b601742998897111d456e1e283a897ef2fdc3ec90bf0fae3a4e00b89ca97ef2fdc2748e93093e1e14553c5cd1b46145c8828e0304f62a9a882d0cd0f0942ae0d280aea0c309fc3c4504f827a051c672cce500bd408e34f88449d270fdc3c14e458fb23692701c05f0516033c03d4da38c56286c3184bf794ce1dd43e9878294cb12b41fb805b00ba18ac44bc6311b2e006c84d48918faa224429f85a1217212a4273919b16e522463ea820f17ee29942738da3112e224403088230d460bdc3c280170515368e532876d09ce13a43ea87830f0a14441fb85cd1a96221c41182cd20c1352e31691990cf602ac672cefd00f129963ea8a649663368c5984c4988022cda50dc1a122ad283e5af8401168d27a60968a1b1d2604a2447ca67095214fc31547e383de2cb2211c6610b41108617b882287eb00540a643558cae1682107c355075e083a122c3850679083e1078355048a14fc1d983f50e161d341e090b9106210aa1fac2450a7e083c1d9835515a212b425490b909ce1d642158421082a108c3f143b38eba1da4254420f86aa083c1d7c4710f1241f45f483b30c66069c1d7430785021e22107c355048a14fc18390b907ea083c20f888f0ea210aa447c245060e0fd429f820f083e0d54254875b085642e220fc7610eda12a2107c20f048a0c1c85c8355111e128c20f8776911f09141aa83072172083c3b9841f8502408a107c245060e42e41aa820f0e16107c1ea82fd1c05107e12283070cc20d54107874b0946195c1fa90b91ee622c44f4841f1086223c672843093d3020c8bf9080841f091418383f52172171c7b983550a7e2b44254875513d21044209840f07aa0bf41078c491089083e1408a0f041d312685c83d51346402415183bb0c4a03e607c85de93d3091429f84a90eaa139c56883f5060e42e433086571ee60d544589081111e107e422841f05021e2428b8da4911f210c21881a3034e177a1fac245060e195c1aa853f08421054211888f09460fd43a887610b3e20ec26587e287eb0c1c44784a307ea20e43bb43f5848a0c1c1aa83f52171223e1228355082a108c210853f15a212a427387e39b4a11e635087e31c590fd614087d50f090c1e1228f7306aa14fc2d085a30e1613843a787670ebe0fd4183865d00be10ae83e82810f0a1e2428b87e6860f14fc23c907d22820c1c2158517210510ae83e88450bbe0d860d18242860f103c183836108561a04722814302f20eec0578289139511e629f84291f761a04007843f116510d660983e118910fd612285a10b461d7c3b3870b06aa14fc1fa865d13d2017a1fac421082a0c1c44783f50857304c8558e0287eb108c21086810286352a1aac2450a7e0d54385907d1b3a11e41fa87650782195c2e38837085620d421a8cf780562d4223cc01f08f238e40d3801887eb09146ce907d07ea195c88281a7145a10cc2b888430d4d0fd61228f731b3a0d5483e870b0a7e168c27084e70e9e1d9c3af914119ee197432d805f209e0fd48b1507fa30e2eaa1fad14f07ea41fa8a0c6230f0615c43f34f738b823dca882cd9d06aa41f4385824519ee128c2e385c114a610ac2128433034610d48b487510992424e2ef8ba6a0ff0d5c19f4cf78e1614fc2d18f7309c21d3c3b3875f19ee413e21981a31eab177c4224cf7a2c6453c21488b319ed223e311888f0f0538fe5ae8d6b1655352e3198517227933de849868088f3007428c84789393227467b488980562d8221ec65d00bd10e65a78b9b006a2c72217ca0b18ae21f45f0442982f205ec1a044258102272220ec43d087e1b7a1fac8af0dbe066483f842f05b60b5c16882b507ea032420dc1e100f50d7e4498cf686ab)) (q (ReplayFast.packedGroup 6 0xd7c5b94819815a14fc03a870b10321d3c3a885a30b8e195c55388391033366c056853f00ea1c2c40c875f0ec2168c2e38657154f2d74015918b16e520666cd80ad1ee614fc03a820f154e168c33190b90cae2e9c456877717a62f845ec87c517be2d7431a8b7305f220641df8ceb919e28d2553cbd317c22f643e28b5d0e161d9c8b18b7321ba453c5a2840117e6287c55e83670675206640c8457071a072472a808119d613242ef4a7f96ea218c458d0971695206e348862a815b01d46cd80ad10e6206c3a88b5d16e608941f4802a913f1ca43c1488b98ae36dc5a5481b80ea366c05688731036222c3b08779094a318c5b9488b90da21cc40d87770f76227c54c85331115206e3b384a10ebe311c6318b7716961b1e01a8b188bb734ec5f9441f903611721fac5f71fa50e5e1df80b106810bbe5ad8035165109ee4c789f4828f367c43d40ad9b3601d4385820f015a0bbc2528f05028e0e5c35f8785220a09ec31683f51e0a1a9c35f87850baa2a9a1fac8ab0d8d0e5e0a3807505de3c146cd80ad0e160fd48bf8d4a828f107c03a82ef1e0a12946cd80ad0e961d84385820f06ca45fc1cb8147209e408c316414786ca01fc11b8f81101220143c081470c5a066c22d90dd22d10e5e3b0874b00fe08dc1b28f8111620e5c3c081470c5a1a7c5b34147828e078403c441f80ea0bbc78284a51b3602b43b0870b041e107c53f917f1a96453c01586bf21321e14882903f00f609ec31680af0bb61a9a6a5ce4511620e5a53fcf0507ea22ac35f8785220a09ec31686c794fe018415282fd0d8e116a53fc28b1c060bdc8c185cc8d7f1f6485f8e9287eb3c147228785220a09ec31683f50b9a40fc6d243f58d821afc1cb427b94fe394c13d83f4883f01d417784a51b3602b43b0870b06ca2dcc8a79168872f44a43c243658d2e18b48278195100a201c36e42ef80ea02b43af918f232a1e0c3c487d71f024332056cd9b00ea1c2c1b28a53015a1d3c3a88e2f083e12941cb8e2f05de1ca48829163110f35544e5439780ea1c2c6cd836514a602b43a88e2f041e1d3c20f84a505de0e5c456872900fe413c8d843978d2e18b4394904e85df0e5c8b140ad9b36294c1b280750e16083c05687770ef2129478282ef1a96221c4568819108a3bec31685d50b9a05c402f8e5505f20e3422b4efba2ae23946e748199032098c22d48879a963bec443862c9df7455c7c8884485df352c77d82ef22f61a9a8d5c0d50b9945ee8bd85d5002a173416c80cf207e017c3c082d305690bbe6a5862d22f600540a082eea2f7106c8bd4efba33e036c4438efaa21f017c06a90ee9df722bc88785f70dad352e77d8844815b3c1410780750e16366c1b28a530ece2dcc8d788ad094246ac05686a70bb646d400a82d90c5202bc8db805f1a96031c0b88399103146de13d82f1056946d620d89caa357020403f91ab0fce46c653e845b033618b28d7cd9b14a6221c8cf80ad80ea366c42284a11df61384274870b0c5a177c056803d0837433420d51a190f62ace5598b70a33746ac8ab42ef80be09ec17782b4a21f22bc31686dd02d2466a771c37506750d966cd807516e60d943a787511c5e107c25291a099230aac1fd441fa31e3e0420f436596e60d946cd80750e6a46c43bc84a5221e3b8c34190dd16620efc52e8acf16ba2e145ef8bc117a62f845ec8b450b061f142008d051ac610bc50f8a1d14421e5c6888d3912c227c449a896f074632443fc4ee3a1ba0efc316812f02da0fec15287850f862d745f08b451b723b8c5f9510fa33e132442286910bc2443a3bcd18f094e46543c1878905b2016c00d877901021f9a8bdc07b1b49443e316917b0bbd3bee04091ab0d3e18b2443c69110890d964208b731b3601d4385820f221e46bc3bb83771df644cc1b28843110e145c3c191b3994218aa1b2c08100fe46ac3f3862d0f0a06941528a5b06c9443e5b98d9b00ea1c2c8d887771df644cc8cf91b3110f221c1bb8015045a25e417980ed221d46ce8cf8697235618b277dd0dd1df614cc6d151b19b362dcc03a91af8ece12848d0d0dd22c5467e28b86930c55221e20d90cd054a221a20dc7851df2106c3f351998746062c09c42998ff20a643f949b9875226e41d24f4996a222146b54e2182da388278fc1771e91352e066918a94ff01640a0888780f60a2a442cb9f0c922e2a20fd18f232a0b6400b41f3a1fe07ca12cc311168901d612c8423083e221c7c0851114ce21cc63184e909ce21b403a88b30d2e29fc316407584b2108c4438f8107ee299c274807510da144435188851a95221e12c888714cb08945b9488784b2108c20f8f1f0ee2299424f886d2332454444388b2815302a401e4a658846299278fc259084638bc8cf9199107e20e43534779829a43342b8862e84b309641aa87790d2e223c31684e909ce29fa3bcc41f04b23c7c3bc9174a2d70d94422503f85b21444882878504f6380a16cc78305b21e223bcc259207e1a4c20f8355233e46843bc84e9093e45ac3f091050f0a09ec70185cca07f09641aa862b23320fda7a7cb5717e62cfa78fc3550d2a223c315862d09d2139c1fb86d9032a466212cc41f1e9e468412c91749b3f367c3e28b431a0a2d6a6cfcb591a0a2d0244bc015207e40dc00b8f1f22051f963c38083051509667a791a1083e1dc427484e104b2) (q (ReplayFast.packedGroup 6 0x106c41a89bc8d43431c1dc441b8e9a1a8c35083b10c4614fc3ac8a9d083612b254ec3b10a7e26f43a687590d461a84311870b08360f023acc74d076242e435186a1041e18943118a8f154e399400c474d953a26f41d8853f0e9a2ab440c8aeb095e1d648a04aeb955a0ec485c8aeb137a083c6018f03054a0a84353819b1a9f2d9c42ac45b10aa1152575c3b10c4a083c6a74aad8e9a0ec4311835505b226da3a6ca9d137a0ec4311874d15d62ab26a7ca8f001d2bae4de874d153a0ec43118aea953b26f44188835076226f43ae853f0ed212bc32b90b90766188c1078be918063c0c54c8809054a1a9c0cd845b16cd2a4e54c886e937b2a4c1d8862305b226f45d34a93876214fc10786251f5e003a534c5f50bc926f634e869f003126de3498697003126ce1e98385076a0b3422b49b185ee116a40bcdcf08b11f96646832a8bcb205c36c43b1876211c421145c583de2c3a2d0c5630ae2208a211cf811e0a106e16c80188763171400789b10846308c315862d21b605241d882af106214cc1d98517001e17942d0841a8bcb14cc1d9851700f626cc3c244238b8a17944d8800f0fca26dc107800f084614cc31483f714ce431c27485cd02ee2a4a4dbc20f001e171421187630fca463c2998629077a431c140884d152605dc28049b1801e083c43989b11c32436a4d9c7e714d21d3453349b18b8a20c44d8820f001e375c2e289b31bb23f7c4198d4a936726c4107800f0b8a1d346ec8b169363083c0078dd70b8a1d74007876914ce3f7c4d9876b13621d4c4db8477084626f40f78f09139a315c03e807b111e1a0c7c083b300ba016c6a745c5801e083c54e8efb041e003c54e8e030b8a083c0078dd91539380e7de86291add353e701913b1a9e440a77dc7e50a6639563f286291ade0ef4140828700be05dc4e590ab232539165508dd98c520eda3f2c7e50c612a7600790db050218b40a4862b0a2e083c1da8c23055e272c72f8e51002d0b8611382e08fc7308c4e545c59fbe272a2d0c2830462005a13ec27d03c112ae3f18b108847003c1078423095614fc2e390b909cf0f746ec89a28957168442684230b9a0344722800f0b42171410784e7111e20c441a84ab153939162d08833084616842fa8ac301a20364107883107ea003c2e28cbb1c8a299c254805d0a723ef46a5876b114a083468189d89c8b127c3b483dd00be430c6a545c58e1612944278fba8b43003c21185a109d217147228a671ca93a4e1e990089c8b1c2c25289a28b43108c2e680d1139612ae0078423041e173406c91470955139e06c849f09570f7423cce1900bd108e007820f08f2168421185a2823f0d0408f833a88f3003c10784e708f212ac74987690eb23f7c65d88311c893a4e007820f09ce39567ef8fbd139539167de8d4a913f052434b862e88f3003c10784e708f21d743a68fdf1062365a23cc00f041e139c44f847885070a0c00b44798e16003c10784e71fbe11e43af84a700b639147ef8fbd13ed39161e987ed1fd5380e3ea913a88f3003c10784e71fbe11e46cbcfbd00fa2a82575c69315431e0c16c87e688f3003c10784e71fbe108c25385391076132c23c82d91f7a01e47a847e587621e22211c70b09420f7421144e78a660fdc1ee870b08470ed41db89a3050219ea007c00f0ef2139c21185e5908e21b2273c00f1066139c0078aeb0ef22a9c3f287690766299c02d805d0a7e36dc2f2862b0c623e046cb86a70036020c3eb8e029033020c55047e589ce003c5758779154e206453384a900b6017429f8db70bca18ac3188f811942365c353801b0fc9380e14587869b6f368c2e64d4b80f601f403c88969033003c3b78aa709ce1de48ac800f15d620642e38c59a17222164278d4b055e0cf240ccaeb093e003c27485cd01b2017c06884e70ef22a9c8d48835153a328477e44e7801e2bac3bc83550bea2b0c27387591031139e0078aeb0bea2b0c3bc835509ce1da440c44e7801e2bac2fa8ac30ef20d54273881994ce368a273c00f15d617d43bc8355154e11dc39a84e70ede36dc44288a9106e1b840e28c59179e2d845f18bdd16262cbc40c8b48910b2a9c3bc800f0ede36dc5bb88371b3e1b1c4424db795d6127c00785f51586083c06c805f1b6e0e1486e88a908ae0aa419d4db7801e2bac2fa8ac301b21de41aa8fd309ce211c4ec4c599662367c57b888495d7003c3bc84ab0eb21da42d08aa707ee2c5a556cca10f051de60078aad0ef2211c5754aad801e1d943ae870b154e1de455685c71a9631626cfcb3116be2f545ed8b11165a2d1c507821d0f8a2fcc1b48d3e95ef00d45948b2715ee2b6c58a821d0f8a0db46afc4011a7e2fca6a5c84f067d2ab600787650eba2a9c5568c59906a41fa556c779094a003c3858aad070a437419d4aad801e1d343ae8aa7155a2c5e16c8f051abd2ab60078aa70e161d743a687630ef2129428b80db109a20d4423884f0b9a3f4c19d80d923360fe44ec862d054a32843c24779801e1d8c3a6875d154e168c3bc4aa79062003a442caad162d20663c78c5886bf231c37e40ad910a2ea203ac34106760e2c06e400f80ea1c2c0568f73103219842d184e10e9e1d9c3af835f22c62f645f08bd30f8a2c3c5ae865b182614fc00783ef1166453c5a2821d08020c445f991b7143e45044aa835301c6424a1afc0751032) (ReplayFast.packedGroup 6 0x21ca8cdcad71d3946564cc85869bdb431c6f6441b9c3a106a8c9c7d905ee104482f845aa3070f748bfc3b7076a050c8ac517b8f4a003c8a3517384361f44800516b8a5e1bf28b4c59b11560ec47e5c7a700c10ec602f81c3076111e686e840f1f9611e28acc28100bd451e3d285110cb2151201bc039006e1c8a894c43d21b53fde1e68ff6a1db19343cc885e9a931cd423b8d49029943961519012a19b038c2ef50c38016085c25b8722a157122c3cc86fc88d3155c23484b6a13322ac0e28ce6a127166c2f486d6a09f22ac2cd85e90d22018421e86d6822f319c2cd85f30cae3e842f2880f032a05a400781c709ea045c2e5504b897a010281fc05d21d92d6e06885d086b72d6c81f423586b63bec11a87a90e2a412c0fd82052136304c288915116e5412e5ae8b73044a412c0154d199a3221ea825c3e9207f08246098f7a96b70abc3d48201188e144484d4b4396b62fcc5a1423586b61ea411a435b86b62f827f5c6530ca2235a1adcba710860d6a65dc5191bd23fa4319816f192d0d6e5e9835b17b21f1465d8b5d1df61cd45a2840117e6287c50e8d39141a25844b78feb207e2dcc1c08584a07f2d745ef8bd9159e29745958e3f19e640648a98fdf0a5e1e340ad82710f0a1e2446f8517127a1f9c15b82749fd72d145e9835b17b21f1465d8b5d17e6287c4aa8401161e00d45b9821d1656399c1b3836d15e23bec80f8fea8b0b081c2c28714a04703b401e501f8e121eac7db4feb8e2a3fac10482010a2e426a7f5c7151542082428890e095472a3464b49118eb242e4488435b97c21e843af876119763bec39a8aa30e2a078c10482012136144428c805f161e2e145ae89cb028203340578feb06b60cf41f38b729fd7038c5e98b45108a0c4410e80ef15e2010c1b68c889a9f03646a74f73828218b2551ccbb0f421d845518bde957b230c4cf8f7295472cac5ae830b078a28c45518a53161e2d141b48abc9547258c50f8aa29fbf0f1418583a29f232ce42008f789ee7136426d85250b113bee383814c9cdf0f144674e65a18e442265dc235192e050c0a987ad0f5632ec3c687351cca1d9c52e8a97159e2f4c5ec8be117be2c3c3e28b731c8a18d421e885f1ab22f04509868913e22a1c7804e45a18e3912732c1430f1a1cd45e98bd917c22f7c5c287c51cca2dcc86390db0c621dfc28b86a11afa104489e4e658c6a10f442f8bc11426160c7374e458c621dfc1dd4e0387aa439265dc7a104691d6685c862c886b464c6114235801e08d438a8a93086a32ec6f4875918263dec1f1805f0a223f7c6cb4759855e10ac3ac8f7a99771d84402901e886b10d44364a93997608246094235801e08d47228a931e06380c72ad07d034e44f2722cfbd0512376428885170f0a07fc02f87e7028641f46b74a939bd22a4c4e54e039e062a8428c86230a2239547224a93829613b46118633085641f4288851700be2a4c00a4de98a3211d43c1856f154137667de828903c2145c3c282dd0fcd366666b887c9a9f42e42e84aeb897a11d255bc62d0c56050c286805e89db052c6118a8f076e18cc85c843d02f614d434043b1887a0cd636e84ed0db508d64de893f0ec2003c55b913d0292069c0d2869f1ade08d41d883b7066a1c521d8c1a70e2a280c1d8820a866b0cd48b54ad18706438255bc9bd127e1d84007913d02922adc38a8209040218b4319908d2172144428c8faf0d02272c549c1a315252ade49f89bd227a1c540a48a030f122adc28890db14062adc02f817b07752ade15783ba952705e405749bd8fb2366221ec659087926c62f69074927f145c3eb8782912b10444d8488d8796218a3bcc5c90ba2035c306474d8fa2238a175c8e3127e0baa394c2af21711a8e02e904a8837018402f43fd855e0ff21d9c14b17e90ec615783b8841f00640a48632801f05343a6800f0e522fa20a6c20f10620532107c3b3041e0ec429f84ad0d46304c0a68c03054a21bc4498b72829b0ecc10783f7076214fc256841b0d4618cc333801d0ef205340408aa10766083c1fb83b10a7e12b43518c1318060a9454947798766083c1fb83b10d460c1c60946a38ef220c435147798766083c1d8853f095a007425784e922e60fdc20d863508ee1cd482186330cba1a8c4de814d032a1b7c44a91a28d470ec429f83b3041e12b420d90430cba0fdc319801d095e13a48b989bd029a02040ca86df15322a82107c20f10620ec429f841b07661d343bc8471041e1a8c00e863302de2232556c84d108e42ca107cd9b041d1c2e6f48b76841f1d343bc8471083618cc00e83b102de05340408aa10e9a1de4238841b0c6600741d8816f029a06541d9853f00be1c2c1078ab717d2300c40482a508b62dca4dec3b3076214fc1078aad137a1a02556c65d0eb2017a54ec3dd00e91d361d8853f041e1d3402f89bd82863eba3a6c3b1041e1d622e0c6cf08b50ece2e0883108360ec41d986630e9a003c00e84710c6622360a6808115411d361d8820f0e990ece2e0875d0ed2299c20d8633076214fc41a83b32172083c5f48c0305b21f5c40482a5003206546a747598eb20c1a2e0c3b12172198c2e0841b0a7e2e9c54e8ad1137a11c4183888c954f010401e85de937b0ec410789bc953b0ec4107849d137b003c3a6c74d21721e243acc627151d1d3614090b88d471d743b484ae8837)))) (q (q (ReplayFast.packedGroup 6 0x46ec3248e490f360ec43a68a11141636244d48d3912be0c521d8c4890dc6287c50e8d89135234e44b08315986e156c2db41f3801e10f41d8411f84c62d745cb8bdf0d06045c3b68059040607cc5e08ba70d461924316862b20923fec2ef860f1086047c5a283bf054a303c3e188ce83e70a3418c8b5d022e1db45c2823517962e5c2448bd30dc62b3c54b8a5d0d0608ec39a8611068628445058d89135234e44af8d1f186e156c2db891d0ca60c540f9455b9ae2169c0e781d1200221e42ad8bff031a3c621a1c20305f601641a18e4116e5098e5cb8bdf022e1db45c2823517962f4c5678a9714ba1a0c39a8263165630045e08d1d205b203c40887a721fa387268ecd1d2251300624486e30d0e1a248dd86491c9240b43cd8a111b1226a4600502d8dc60d2c7fb88d711c61f4481689db143a0b1e80082c710f940b624489cf134e300268ecd21022e0bec3f1cf7307aa2dca1cbc5bf0b6e030468e4263972e2f7c08b876d170a08d45e58bd30d060e9c131878d1c9244a45e04263822e1db45c2823517962e5c2448bdf17a61b8c341873504c62f048dd86491c921e6c3f18a1f143a36244d48a0d186e16fc43181e3072d0e9e3d383a68e9b1a1c3448ad72336235c3a6887c9ee70a047f28fd913950ec61d8805f21163dcc4e548ef89121b8c7fb81e911ae3a5c4c8891b061e22dc25988ef0aa614123f1c6831a42098c5e086870d121f8c288902d0c650d0e31a8d3106862dca663c79b198d43f621e86dd02d218b278cc82d0b5235c40e781d1200221e43e883ab074623740ac8f18a1870d2c46b508ba11641e649f9079002d42fe00f90fca0f31f64882506f915631aa1a1c381115631ac827834320de0372696c51908ea34b4725436580ba195c6338fe906ca455c852403b840634c47ec807b00753f660fb827f0569390610182fb00b201741c088ab21ba3f6482791b70686390406e5071808a1372837c1bd0d9e42fc8ae504f871a071422f4fd9915606f4635403b80f201f401d803f04ca0e046d24e458a223ef2716c4ed20de0052690c519127e26f41074d159e72017a4eec1430c6522462c385110f11161e83c805e83973bf40e587c320e1098e0078263076316648a342638762097c1318fba874f0f6c17d83a687630f7489483a78502080c15a411787621e8c4ee8b5d17be08d41d887fd1026203c3c68b0f17962f4c5678a5d0eea13443f487350f4e38743d28153022e2dcc4488bc100560e9c0d58587232e2e5a2c3c6e3200a19248dd8f51141628546048c57138e266c35b8cb70b0d22465ae8b73161e2f4c21e81c31f06180457883a716560f147ec43a796ba0f9c690845f08b62d141b383ff1122341208bc15316ba2c3c34183a7232e045c01543a78d062d745ef86e3159e2a5c52e84d10e6a2e5c68a8bc10d0e1a248dd8f511d3a0e9a68ac68322d22dca4eec3b10fd21e9c70e87a513ba42e471649dd846a1dd45e98bcb161e2f7c68a81530f1a1b8c5678a9714ba134439a8b971c8a2f04802864923763d445088a0b142a302469c8c57138e266c8b98cb713b939560c286b69c8b10f4716ce4516e534560a181530f1a1b8c5678a9714ba1cd43418759172e44a45e086870d1240148dd8f511422302469c917317d50ec61d885cb8f762dca210ce5f2216272a1d8c3b1046a003c3ba8b73084200ac5ae8e2d0b962e9c8d889cb1533052c2768c7b077a1a7c143801493bb2fac2c386bf830e1ada210c2350eea2dcc5d388ab0b361a442f4904f08421b7c3ec81bd2279172e7de8dd70a22431a1d8c235001e1dd41d88b73174e172c86e85e3236228cc2e790b901a20bf48b889ca87632f7c11a8bcb17a61b8c58787750e6a2e5c5b983b11caa2d7435f89dc946b341451a49dd974e1b8c26887e913ba1f3c65b8a1f1a722a624eecbc11ea21b8c8dd8649159e297468a8a1d144628344e38ad700ae267c4ee4d158dc62f048dd8649159e2a5c52e887b10fe1f448cd8a11142a36244e391a89533351451a49dd9782161c35946bf97a608d45e58b0f17be2e5c3ba86e316e60ec45e08f51001e39545ae8735237619245678a9714ba13443418ba70d0e1a248d884211e2e0e9c288863313ba210c3c18a99168a1afc3e18809119e065468a49dda2be067c89e43a78dc60e9c3e889dd22e50e9e5f588e712760e9a7a8c1ed0f3646e21d3c9371812054c56b83c90d022844505862d1a72257c09790c304ea0e9a72ac3d31c5a460c5fa83b50a2240b40a48287127e0062716c93f0bb71044209913c88431f5c2c884c11c590ec62cd8e5511562d741d886970d2644f43ec84208763166c8bd90dd11561cd41d8916905fa1f0c3eb87d9227a06f46908b450bb6351272ac59b22f6460c7a886931ca940b67de814b13951f8e8c1902d159e2a5c52e87c30fa22fac604815300be1a0477e87e2a3771e6485591b9918e40127a8c3dd2372308c7f4862b1396145c14489bd077605247a851b9887a0a046018fe50776272c3138fbca36b42e486d517184fe45c28d8c51915d539160a18e44a32f42e46a780d9232d46be6a7805e900b431c8bf45cb8f4a14442cb849f0cbe151208bc5f30cae319c7d085e5233e3fa44078805115605a40ca800f022e071c88285cb019601027adc0151eb546a635a86b3030e238c4cc8587091614a437e51a3988e) (q (ReplayFast.packedGroup 6 0x2d6c8d885f117b21f141c6804b0cc219946098c6305f23f647b989cb16ba03bc094812b1bca06e463d8015060625e427a8b4509622fcc69d89fa95df1ebc5fc8667037e04b409580d502d631ec5774b5b90e60f6463183ed0a2218c46d1904902512bbe18186310c5a0fdc75e47fb90e611b219ac38d0096196c45181c50c0233a419a87fb0d261a5c7ea912f048526ee39a89ba9533199443649bb943e28846c48d3913e226ea51ac0d5158526ee3f985750e6a1b8c3e28d49191d23be37187c5186a27344e78c3b13da1c7c6b087f28ffb11b411a803b0ee62dcc3fe8381195e07e466983e910e61ebc5fc87b1110e03346d1851912e1221e0a18e250b0d1ff61c083e9233a304a3f1c20300bd172e8ce805e8763446c1d891232011156e31a8a210db227c42ba87f28a0b089c8864085810a0992236c03b046a45d221ac17102e60cf2217c78d0855108632c85950dad106e5d2806317510ece04f80c4876317ec7e9431791ae3a5c18b88b6874f1e94722403b80762f821bac2d7076d0d0e1528c0e85c314241708544862b0bdc3ec905e85c31ff42b941f38cc2332a0e5d0c70822116a0a6c9cf191a3aec4d0411f8702080c132403b8b9600ea08bc98508d100ee5d3814d16ba0c545e08735022e1db45c2811f17be2f4c11a8bcb0dc6289c5678a9714ba07cc2d88611007628d450f8a1d1b1234e4506896105c2352468f8cc715ae237c460893d06862cac2e88b5b01b2368c696851100be38744e5827f03950d0e486830b22a63f7c48e80a5027216bc036800b04e90b864e78a0d1a3e0b8201dcb5d0e6a18d485c865f0cc61e9c17d8b73001e28d450f8a1d1a7228346968e3f0406355401d414d974e1cd40f98bd3046a2f2c371814d143e34e46c48d4906860dd454c89cb074e0ec21bac117046a07cc5ef814d143a283439a8bd317961b8c50f8d391b1235241a183b306ea1f5c3ec913d034e3a321bac23503e6053439a8bd317961b8c50f8d391b1235241a183751396052c63d85db16e50ece31a90b910c61e9c17d83bf1ee5053618a81f3023e045c3b6823510f621fc3e183ff0762052c2768a99151e206485c8435029a069481a860d0b910ec672f842113961e9c70e851921722bba18ac1170eda08d40f98ba70cae206c5338314874f35bc3fe814920f10dd61448c2d1c9a1e1428b80590f1a46d461a869f03c6324c14143438a3234b40a186630c610c5632b89ba829b05345338aef1c3907ce08f8235022e1db439a861114ba2a5c5678bd317962e145ef8b970dc6122451381f316560d0c50e887b10fe1f0c1ff837516ba34142028b73168a0e9c5e091bb0c9239246b5879b14220c544d480c10b7d0e9e1bb82ff0eda0904455845d08ae070c0de81c500be106c02782af0b2609941168ee886eb0ffc5cb8bdf170a0dd45e08e490f1a0e9a1bac3ff174e2a64348902d08410d0e24486e3139e283461b90ab06963fdc0f488d711b6264474b850513420c3c45e84b308d907ce5ef8b9706ea2d740f98a1d1a0a295a0f9cb970dc61cd43b68b850912273c4d38a0d186e1bf40f1878d174e07cc5e0864910c616fc5b983bf016244c20f9c691068607ca1bacbdf06ea287443d887f0f860ffc8c187a5074f108454c8ba686eb0e9c1ce83190e6a1db45c286e309122b3c52e89cf141a42ac37e878d06ea288c4e38ba707622f0432488630d6a057c85e43b18d2244a21bac87b10fe1f0c1ff842107662dca1b2c1e913710d7e19185ba85c3331c8cd426385fe0e0445590dd08ad09062cc917a83630f4c80a411f97be1a0c08b811f03622cac1208b5d0616098c85c87591fd218ac09785110a2e017c09e8141227a272c3ec82f5050a0b8483c83ff0f1a444a131cb5d165608d45e58bd30dc6045c3b68b85159e2a5c52e86830e6a0a343d3836517821a1c34482631422362468f835f0c9e0c521afca0b12be28444a48bc10d121a1c1468bd3159e2a5c52e831514ae0c2c1e28401119e36e47ef87d102ae01cc198893d1e85098e3438b2b16ba0c2c5678a9714ba1a0c71f86350c9a18b48cd874d025e458450e42418d0646d43d382fb1a421f8a0d8c11f0d06045c3b68235036242e47f4862b111e14448d741b1822e1a0c08f824116ba2f7c11a8bcb17a61b8c3b68b85159e2a5c52e8735051a01643d382fb06ca080c0078bc1174e1a1c344911b009e2bc41318a11142a362469c89c71a3e34b418a81b106ea193c35d87c30aea0d7a1bacf17085d0d7e02e82351dfa221c8c2431591ae3a7447187d1085d098e8768ad70d121a1c5678a9714ba1d3446b8a1f11c634e43e890010426088c1328375168909061d391b4823f2f7c11a8bcb17a61b8c08b876d170a1cd45cb848904c6047c595824106961e6c1af424194ba2a5c5678b5d06161b8c1208a111b1226a448e8d1f186e16a42d381e9117a236c32980c11afd09065ae830b078a122437188630ca2090438089cd13ae246c4a785b3066109065678ff714ba235c49a890706160f1424486e3152e184447781e9134a3a5c48e8963137206341208138823f098c5ae8b9717be045c3b68b85046a2f2c5e98acf152e2974341823b0e6a184418c8315178240b43088735022e08ec11a8a5d152e2b3c5e98bcb0eda2e145ef8b9704c62d7418c831517821a0c08f81f3a17e07ca18ac4890dc6) (ReplayFast.packedGroup 6 0x229468588589c630dac57046a390623e5441a88ef106a1a8a712c2af00bd1a8e3518b66997b20d467b46a3906a1a8c08d88370c5a02b40978ba916722eac58f8b51080232f46b5411b914e00e41c288590c5a18ac7188e25023538c606e833d1c4b144486e40dd815605ac06e411b867a046c8ab819f08b11a8e41a86a2862f1ce418b4dff905a309c19e46a38d46229c5b34da39ea61e22351c6a31f31343e371848918cd2dfe2a18b7e8d4700e435182ff071e33be677817b02ea117a677ce1d0d022dfe29d88268d4720d435147fd878a343a351ccf7007220dc3518385106a216482187fd0c0a01345a78e1d0d0213ac85f8597099e13da5a7c3e71e711ff641a83850d4618d430390e100b61e9429a87fd21361e243e1801b202601d41df8b4f16b22f545eb88cf16812d3e5a78b9f1b4633bc5bf87411611368e6d18b511756100459c4da396a22ea45228ab915062e8418b8b78969f2e645a78b9b119e2cda658c02b16b1319e69a85b693d312246c840398bb600e463387739cee2d9a01cc7730bb620c401c44db86d20dbc56e403998ce32c42ed89e90eca00e483f427b84f6136a605cc0b17410bbe1778bdc9b370b6c11c4d8797b61f145f14d7f97921f145e74d718a861f02477c9e1175512ae5e68be3095623ba6b0c2091ddd355632b8d378bea1722658ccb11062176a65dd0dd086a1162658c5db13d200e441a85db106e1d943b180511df6213c4268cbb207e407c38a82012136145c2888cb100be01fc03d8435019a05047ea80fb015d32c63f386ac93d3319c4f44c59974a302e0318baa955342a442f49e993d2176c4188baa9503054c02f49e98072278620d8ba0807300e43b9cf950bb500e62ed88311e2200e477385da8073176c41a803916cd1d3606b838b0bfa27a201cc5db106a1d745d085db0ed220d45bc8b510bb6229c01c877310621dac39a802b106e1d345cf8b03148a2ce4573840118920db42438f7912a6255c4aa89cf141a277c50f81ed15ae2a023a6c0d70bfa31647e940398bb620d401c875d174100e62ed8039106a2d9c2ed883516a2176c3b4883516f222943b58735106e1d3420fc8a50ed21dac0288391038a180c09586df1faa068c20f474d96062e2c59c8ae709b31224624408d89120cf419d80b103c632c201fc1db007d00e62ed8d3718ce2d4441b80378ed22de43b58b9f006e00e40468a1112aa2c0c59c836d1f2102363b58b9f0e6a2aa43b586e3173e2b5c6638735139e295468f8b03015a136201cc76b0dc62e7c39a89db13c2277c4e78a0d131e271c5108a551a3e2c0c55c8043015a2b5c663808d0072355201bc6e30ed61cd43a68a11141628546c48d3918ae271c52a8d1f157200dc7048b0317162ce48b981ed08023cfc1e483168e9b1dac39a874d13b62aa650e80ad15ae331c42f8799148a2a023a6c6e30ed61cd44e78a551a3e2c0c0568ad7198e1d3426cca811446271c50f895509b21a2435a8183167208748344a819c122c0c26cc6e3006e45cc26c84b51572302a3a6cad713c2277c4e38a2115723824460891503661ad4541874c89b300dc847871f15521f3c605408d95ae331c26d84d9011a12245408d558e9a3dba69bc5db0eba2e84633c8350bb53126021840106da34da534ca1110c11dce32b8c670bea29a43b985cc953331245a747bd8f7a2a626a7c3691655352669c87249a5b082438a4d218a5645aa68ec22722a9346e1018ee2997b32f45054d198ade15ac23a807c9827325c3bd865d1825306e21e862c982704f43174b5b8dd2123a577cf49163d2b3e28b8a0494cb145c53043f9981e0a941fc41998332068c09549bb870244fa3fec51118351fee17c84548ee706548ab46ad8f0a3d4c38a45db9b3600ea275ce1d127d0c5e371864910c628446c490ab1416257c4d48489186e39242db85bf0f3620b42d383a50746055c0e8831688db0e3422e44238a32108a19ac0591a9d0ade077803c807700ec5f042359b46174201dc23517962f4c01d8bd9066a2bc43fe8b2b08da08d43b8873514ca2f043b9878d17f2199c5b98d41056e2e5c5d387c50bc628cc2e684eb1f0a26ec68c42b782a61e343e286e3159e2a5c2ed8b5d0d5a169c2d487fb139a315c43d86831fd20ada3fdc6e30ff50ade5678a9714ba1a0c34386890c5618b428b813d028244f44e582b7039a2fb2356c30b15de3a1448d89ed134a1fcc3568d168bb7050c5d38c7b0c62176c7184a5797f2199c60888708ee72994236803b001e2dcc3b986610ba2452c8a885111b451fee61a84630df91dce3b98b7308da00ec3fd8d1d18c51dce19a8af1172e2dcc0078bd300762f643e286e30ffa2cac23682350ee21dcc3328c1314ae2d6c63182f916ba3f645d3830b0c6a2b3c54b87352362210c4e58b45012e0dac5f98a1f143a25240a68dff1a36118a52bc33515e22e5c0078bd300762f643e287fd165611b411a87730c6a2dcc5ad8b5d14ae0c2c05f836b17e6287c4d489491b0d2996532846c9a3b144458b4ccb8c8e16fa459c8b310d932be82283030aca1e0a647c2811fc9300633290c510dd2ffe16a81df04710cd619a8ba69103287c4404b5b87b2304c17c8de91ee52bbe7428ea2866b08d401d87730ee211b45b98335071a012c2f88aef046a00ec3b885f117a61dcc2368b73066a0e3402587fd001e))) (q (ReplayFast.packedGroup 6 0x14641074e7d90fe21ec1ff87c31cbd277628b89dd09d523be2ff876310b11a5601c869519762e8c73b88ee9bbf45b45a34cbb80721a4c1c288a90d2e43ec17b87d9062a117c86e82411bed2e463018fd4955722942ff859b10b23eb47e74a6b9e8e2db201bc037174d1ab61888e7c859f0e047da41cd840e368c056c26f04d60b3c11c403797462d9c73b8ba916ce00dc4188039194239dc40c868311de2eac5d280ad0f8a35643c68f0315421ab45f487850a223d4c1e0419ba1ba0cec1048ad0806f2d4441b8f1f16ce00dc58f819b10621b8c73b882900721a0c5d0875d175602b459c8cdf1a09066e41886e3070a00e45c887a1127e1d7438786a71bbe12840d390dd155500de5d18b1f16a220dc73b8ba9106200e401b8ca11cee20643418ab9175629145418b8b174a02b459c841b0f8a233c6ac83111a0a2e841e383c90f1a1e5450f88d7123a3a5c35681cd001e29aa01bcb51106e00e4418819b0d4e15c42b18b8b114e206473b8683086632ec5d58b9f17522ce45d08d05006e287440e8a0d0f1a401265dc75d114e0e1440e87b5197624ca0cdc8a7106239dc1c280390d06069c0cd883708b20efc5d58ba9015a2ce47dc88629a63269c50689a11a6237fa78fc6c3174d31be45582f70f421f6440f4c598dc62e82577c38f0ede21623b9c7a10bfe22943b488590b36338c4138711002e0aa412e820a8d872e8c5a887730d850e5642c883707292b1e2ff8ac68d873dcc5778ba90d2e1a4c34a868316ce31bc3618c591e3e1d945d046c391521b3478f838f10b21b0c2ff804f21f60bcc22e8c9304d93c7e01a8baa98df0f1418c8b6717163c7c1858bab15ce20dc59c8d0518de407280ac5ff0b363cbc809c04d1f9d3c7e45486cd038a0e443018fc10ed601447ea812d025603b412180e105ee105c78f4ced871e33b47974ce3914a1da42cd8ce29beb229c1c782ff1c6a1a9c0d38df4a0073d4c3c24095904a025440f4fdb8dc62db2577caef17453d266f18b8095df3dcc341831916ce3d244188bab174a1f1443d8a1d141a2bbc73b8ba89e933d245a84fc1872218147474f498f761a0c418883717562ea459c8f491f7333546824fb18a7a0c0a7d4c2f9040a3af27d3c4a100bd3e4632e8c969ee700e45d34c358182192c2dc47938f2607c461a4f6f99e63ec2092c04b024921ae4358daa8f671d7c3d94f6387ce42ba78bc5a521bd3c067718f169d173a2c7b745779d1615da716ce4f1e0133b64558cec910f221c02f4c7d829638b2092c5fb02491b2e02c9128883f0dbc63e43558d960d52175c41f0d99022e04582ea9ebf06748bb48978032225a79fc17921e921ae4358f629e731dfc82a4f0f914e4142606c28918191b263a08f0e80630c64018421f8dd6087a18ac6c90629304e34b8c12936710444d94f358e7645ca273c05d09cd34ce1858d32946b17dc51a411f85f2047a78cc30b22b53c5e1598fa8952b17b454a4cbf8b3632fa77dc6610b913bbe2e38fc0805f228c0174ee788e23d7a771c2b31f4d3af61c68fda843f1f2410f872099cf1f1c5f5493f8f4224fa60dc09b137100e641a877300712e0e4138e330b3900e641a803886f70dec3a0873d16190dee5c1873f15fd046e6d1820704de09ac179823880730dec01c8b6719ce0e1408d88a90d9a21642ff8c1b21ba1964315918f0a6e1c3a60dc33b067a082406e8c1a82372ea401c837b16ce339c1c288310236368c5d180ad174a2eac7568a6b8f8a2a0c55c8a4516a2233c5f983c70792287c50e8d39141a217c3c6879514d61c4446d8b0304121cfc6a28a6f217e1ba44fc809711793aee1038ee29b4708047dc411b80720dec5b38ce7070a046c5a789330d0233de29f870e99cf20dc5b3837b19ee2ea401c86cd1662339c5d18b8b16a22e9459c8b1f15ce0f1405f836b065a251462b88311b45339e01c86cd0f42339c49f870f0bfe166c56484e521f133de5d48b5119ee20c45d180ad174a2ce458f8bab0f8a39ba351c7c5080221f450e8961141a287c1e288cf0ca619443514eab8c0a41b267bcb6706f600e441887a10e1e339c67b84e5914e3cbc17f84e5104d339e67385489c83180c7204ea387123ed2722c60307162162351ccf12032235c48389350d4515263d0870f0e22463c2a44e41872621626fcc8a50bfe166c42c86df0dae342c0e0843d186224cc15488269bbf1e843878711231e0824100909a9b473b845d54ce78f421c3c388918f040a07ec84d4c0b85b2368a1bdc83506f62ea23fec8a50bfe21646738d0a86f720d41bd8ba28d9b22a43018eaa86f70dec5d2883118151a8e4aa83111b7224741d18f6514e6088c83443558d9a0d5427e44d98c5618b41fb91370bfe012c6ef86d509f90dee35188a509b20d9c6e88f9906f641441c2838f106a2e845988ba316a21b8c5bc8b1f0ffa2c0a673c8a50b36339c36b812118fe0d5627d846f06a9342e452859b0dbe1b5c0ba843d038e02048018d018f4e209a26cc6a3114a00e442c85eb09b22d4267fc36f1e691366685883709b133b617f826d04de076c85a821108be0ac46fc44d98d4600e445288590bd62e8c01c86a3114a21643558d0100721a8c45288590c0617fc0278e410bd620c43558ced17562e2c5738cff167213645814e4185fe09b413781db04720b7416d88250da61172685c6a30072) (q (ReplayFast.packedGroup 6 0x1b547ea43a794ae0722182c305039200e41708283175229ac5bb4305906e0a0c1ce80390392295c182835596ea29ac542430583921dbc0258e4107260d5418284d917ee08e2170c5ff1136196c43883e3218a16544ec4283839200e43b184cb074e0b8403f8282874f072401c82e1050e12bc1d38cb900f50e9e28c84971bd23e441d344afa112397a170c1c9099612ba141c083050e29f416e828319720b82141c2831bad0b86762849700f50a0e17082828997196c3de44af841e369434985171a6a197469f843c87fb409438942e194063dcc1fe4241843a1f14677420f8d2e083a01cc1c9007209043618b6719762c7a120cb670072072445282410826104487d8d4b0fae12bc17085930d26209417e8441087a1b72120c03904821f6401c86cb048300e40e486710482352c1078622848300e40e48b670482365a170c593114a359c007843d156e1b7426581c305c2017a120c2411009365e0e48671114a352c10790fb0b2612bc40e4d4b8d261a5c87d4ced914a1dac6768e41009d30561db83b50286052c872807498030efc54ec87f19aa218253ec2871b751b2e14387851ee6387235ec2b11539188e3eb90fa895f1b2c70e43af86020a8415583b4839b3ebc31641cb85a2209201cc1c903961b0c5b38b1f106e1a540e486c316ce2c7c1c288a900721a5c3498c01009e36b40e683af095e188c168907d08be070c64b462388b2115c0e182d3059a325c3c244af88661f9c53e8456875f43741f285110f56426a0e5c1c9095e1a4c34b83af1152188c35e86590cb610f40e58d27112d072e17881ca8c4707241d788a92062188c6064c018d9a0e440e286031faa1d940284b91872207145c8462383920ebc4549035218e188c681838519f626cc10490f1067a017c0b8845e8c470ebc2579035218e072434b8693074e20148c7862908220eec00b828118290ebe0e484af0d2e1a4c3418c010c6a189432d8623112e2ea45d583af077e0dd2311c1c9180210f4257865d0c4634fe1408c970f11300660081c914ae30364f08baa94af226c52b4c01906e07243de84af0d2e1a0c81a83a7231e18a469f843120fa0dd43c683bf16ee468450e8a0d10c22ea23dec89b0f7a21c2276c04f04dd12be27681c91802352c257862d02923032257cba90c6a196421e90c7095e104c208889707fe10ac532878d0f8636645d544af887a323c6eb84ae93c327845d14d65861240726a5c1c909da22a481a8d271fd2129c69a851701b61b7436b81c3109a345402f4d359fd2308c6cb8fe50c5d349e81a865d087a325c140842b060e189c35044ed8392300469a883709da303432c843d0502352c75984310856349c79c8a609a9745fc7d78ee30c4e1e22606cc230c56467c86d84af002e30347d982af1bb113b641b8d35039230040e484ed086241f44fbc7ad225113b681a81c909da45fc8c18d4b13ee35bc0a18c9707fa0f026a5c5191fd210f477183069a33282c62b8ab310f912be6a585191fd219642578a61140e34642664a6b94d62dba69fcd6f23062a3c1de8c158efe305269ac1c9029218b432c843d1f5e349e21582811dc60eea68ac71305621c3a684cb491bbe2d02107c20f029213b46b78078841f01fc040820e9803226c32d8d27180240c41f190c50a7a30a436e86d7113e180c0e34c4d964e2cbc5969063164927e61b58d4693bb08e4136486b913a21ac81849c985ea1d26116826c86eb0dd41dd44e5904e20741698300883720b467f423d8e6e393c6268eeb0dc6160c7618d43186e0a6415d864b047a2362181c4fb09f214e418141cd8eca0e240e6437b86f62f4458587491701072641a81c8875f356c8d043a7962e3f9431841c990622d9c01b83af0836139458f8d03074e072482489f921ca08343d38c0289cb2e7c5d58b6708361eec5d487e917460ebc5d086e317162a0c01b883716720c240e48b0303de1cec7a88369043a053449589db143a09248008f351c161f3c045441b875e2e845d58ba316ce39dc20d43af96ce00dc4e484e51a060e144ee8837114e26cc1048201127e3d1c3d090fb075e345403c49dd96ce00dc2728cfb16062eac41b90351672460c81f83ff15ce0db46b244e596ce2e2c01b84e513b933be69f887c8a3f147c43145499a6a345a272c75d127e3d1c3d084e5137a1c442a490fb140636f420981490d4127764e48ba9206a2e7c5d5880507fe104c208916721f6287428b8a0d200a1e34781908283931eec45382ff0ed60e3c6fa8cef13ba436c316805d00b21e9c1ea8149137a209c22f8ee90b3a3f340e444e5914e1d7417f84e51a12209a828d03510093f960a18c969c8f0f5c64b43af89360ebc8c14d65974608745d291670f8a1cfc50f89551a7235941a643a78512414489c87d7002e05241dd83a707b934560a5808120aa391c19c8fe51c3e3452723c14b015e391c63e5055819203ac05750518fb20a1c89c5049a1ca08341578fe498571f046b88c2a9a2b052c86d84ed0c660eb42888d149b7b1ed46de504380b20824618503f871640b281ac7ab0a220b645508b172282141c319814b1b2d3a8e3b28ea2a05b0f747dd833d0412034c02f4de78ec6379a7dcc7ab0b0d2a4e3d48a931f5b1c5400787109d871cf47614f7382860ef27a3c75d1e953c7e184891c8f7b1ef48624a5794ae3006600886c841f) (ReplayFast.packedGroup 6 0xe340258015010203cc07881b902364034054801f207902a621b838d002a06e471480d301e603ac078804b01023f3c0ce81a30152049405684f904060ce4239805f0a7a0edc6054015802a03ac21b838d0096035c06480d3022203b4054812509f212ec25e824301fa0bcc3a440ed803e07e46d18ce1002e03b4260903a824b02a424990dd00be0be41ae40eb886e0e34025875b099e03ac12184c3024a0324420883f01f903ae3ad838d0096416c21b80eb034606e403c8e29097e034c27d84f90a7243743fd805e899f08bc179826c886f17c43028ba686c737ec31b8bb686bb094c136845506ba08e2129c08300fe0bcc1368c9308a904961c6804b1c5213ec27c81bf0a72045686e911d00bd03b601e80fd03f208a41354015871a012c19e833f137607e408a826d05e611342258de3024638a42f8812504a6090c00a884501da00f425d9124802b012c1c6833d022a09b4225812305e626ec19f81f9086e11346f18e29024a094c12185f1107a03f400e80151bd63c1a129c5f101e21772092c38d067a012c08a826d0896048c179833f03f226ec092824301d632ec01e412589861f7c3994115871a0cfc0fc833d07a626ec669804b04a6045475581231c520d8c3008125107208bc3968731224a33cc67284331dd211742c588ad09ee150472d4125871a0cfc0fc84f2822b0e3419f825303f20cf41f383e507a626ec7da804b038a06e42278de3022a04a409285f1099e175c11685dd9b3a21122ebca5b1dd2162c2eb84f70ade303a2ebc3f71a15133e1c6833d07ce0f941e98a5b0e5a303a08ac04b022a133c11787311dd2162c27d44cf86c608e404182dd1bee0c0c2ee84cf003a03f2279c38d067a0f941e98a5b07ce012c091836304720b746074015871a339419e83e507a63ed402582ff05e6113422580151bc640340918e290b16175c30084f709e6342e2a0909a99e70e34025803d007e3784225826c99cb03ac0dc8de0997712fc8924cb98e9e1c3a647c5650ae21b7a63ec3851cb130be3b18c158bf242425fbc0d9071617f485b812c97e30fa444e886e97772d746998b2a971f044c2ef4185830a060c1a743878ea20e1a4c9c993172d29e63d38a79103d2ade104871080271e540094aab8e6a1c5a236c1b908d901d62148074954b11dc2df486b8a2e2b3c3c5886b00360a2a542ccf31fd63dba4f9c7c913e529ae75e8a5783b608e24fbc139075127ce111900093c3078c7d6408f97b2023c58749b797b212be2578b8493272e142448bca8c132e3c5f88bba89e70fdc82289930c1213ca4d9cc31040a017a4c9d045222d25ae3d48aaf09561c5249fc45708ba431c86e82b302e60fea44fc97f096d046622d811908ad0b162fd82c4912f0e6422a486b8102145c82647fd8ece435a3f0c23904cd1ef63a78d148ee70e34721474384021c52292c52b0a4a1aca383c4bf08e91b56224844f1fa91b2e1b48b448d870c148da46bd91c6344234ac0d9231519c653384a90f0e14e416688208cb717dc552462585f6080c13746238aea34ba2c3c1ff0e21136617d826f056220821c3c3871f69132e22c8c9108b912be3a18bca84ab0be422a8255056912ae383800e885f33945aa42f187aa0bc422a442b837234a2210d0c70769107606585ce87fb299c3c543e393263bea1e8cc2f1d8a082c02e84a687831f843c543559ab621ea182c2810f4e1e12170c72f104109861ba8c7c841f227481841cd906600e64188038839722943b58e40807320d4010c1c9007200843618b67163e22a41c288ef0d2900860e480390bfe072c0108e8f1f821da42cd8385202a1a4c787841d039900860e481cb115200e42ff8aef0042340c1e98385136643c4477845f067a43940e280dd077500860e481cb115238ec01c85ff106e2bbc1ce820f0826104401088970d26163c36b86df083a10f40e288590e6a10bc13040218822104c1ff88a90bfe2bbc477836705c21a4c82989b72206005c00a8f5b206e27cc184824100410b86693896a850722a42ff8aef0d9a404a107c1cb039222a401c85ff15de21ac1078c0c84c3013413089e1150909865ea8bdb07a211dc255420fa0a2072a0e6c5ff11521d8c5778421218e07341fe83b50286125c501805f1c060f020e5c1c9007217fc14188a50ed221640e58aab1c8a1a4c68541cb839200e41418769114a20dc2cd820f04c21ff434b8eb3039610c2130c7691bf21a5c170420f839200e42ff82830ed2229442c86710b36083c17087fd0d263f3c130839502422b1c32c86251f5d09863b482611b4a1f6441242e1927e1dca141c283106e0b840e48a5706aa0c141f183dd0f82016464786bc87c71964288889f1d6610c416b878a86ab40d418287ad087a161c143877f113e10c2170c2e105060d5460a83df074d0d56141903523050c1683e842b086210f434b90da85c30a0c01c81c91d460b845358baa85c31dbc2ff838910b2226c5d44283839200e4141883705c20c141f1839d14ae0d52170c2e107c720dc14181c909962dd45bb83ff07c641f43c68c97028612bc1ba43e388621a5c4fb83e2895f0efc68c886087c71a5c215843d1d190c162ff804b07260664218808307c50a0e141830505c3072401c82e1074f3d545bb4305860a01fc041883705060e7401c81c9074e0d541f1c5ff0ede012c72083931f9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c7a701c89d0dc6310c5d04bd1977a2ec45938bd717a21a1443f8a1f144626a44e38b951a863d245764dfb8d0a35626fcc663007137a67d78e0302de017a6f1c5f51b1e173478e8de1819e01e26efd0c7076d27e618489f88d7b1a2435e4c239fd2308c03c435d86ba2f52076c9a9173e03b45c54dd99fde41ea05ac5a51d8e16dc7fa80bd016a3b726d2c2890775360e31d8d831bb9365e3748ed28ffb128c3fe4d8fa14643da6b4cc971acf1c443878209094a017a6adc0d91a9719b42e64d358a16272a697c2b104192d0e5a18bdc9a53104c1da4d27a12a0b5c2e5c413139501ee4198f8c80f301e403d407d8702396486e85ca80f701f403d89ca9a3303642e84d1580fe0a2c685d0c70826116a679c1c50c021dca397c76b0bfa20dc027872f04d933a65cb863f176933963ee87db139511ae36e86db0b36182a0ebc963136a28441d283a30c3221940eb846b0a460a4c74a4ce195ce2c0c5bc8b8b19fe2e8265dcbdf06aa2f82648c45908ba38846484c838542024a632cb5106222ce2619c5f31e4508ce0ed8232981f169457d4bbf83d2001c79b832b02c63a4211ad0b904690b2e43d82cb10fd2e661c68c82969724dc45c813513712bbe3b38cac95d7160c31d8aa8910b0e14454885887eb39141fa80d7110a428a571c7a910da1c3c56ac53f18652b367ed891c957b15042e44431810610c2556c48915c501d67ce807494d317242e685410cf51bb61408db080eb0f7c43886ed00ea19840e646ed87be21c4534801b1c36016479e407587be21bc438854314d21bb41538db100be01d40bc81dd1e752a7e1ef8a9e954f35a45d14a9fa1923f0a11fcc5712e608fa535d0e5067529a61ef8c428a4b14942db4a5b80862af252bc21d2289279e65b87cf0aae1c924eec7a91d9510b64d3842c93af0bfc3b68dc6939720f489e49bb93522e524b8c76b18c920f641a90fa8f8f1d74662479d8bfe1da456647918b3613d23a4c059050242b2398c7ad20ed1cbe52b826e8e5b05ec33f470b8a7214fc36e46f1877e3b4236ac53f068210a42e3867885d720d441b86cd038a0bac5c880811559071e7e780811cc21b5c36f8175038d03ae2b784fa813b22a42ff8aee801328344d385a51da2217c2db829f02c614b446b88c100ae23d44be89e70daa0024061832101d62682004c009013a1bc236ac9a70b4a16dc29684890f39154e004809b1e2e01942a985028d4f150463144ab895635522ebc1a5025514165238a6889f317d456144e39cae2f8a267cb9f175218ec5ce44bb943e2554752419f87760ed40cf8eb289270ffc1da841c88a7449c5c5441d8e162d2a206c63f1b310e1e5ba863f16c90d8e819810e86bb2f8c6c3887a8607087425a87c70e490b866998b4a85ab2a3c82083b684bf1a4c2c786d684ab2cf43428b3a848717f420e421190de21c43d88db083471e447ff414f97ae1cfc5a4821d06d20c2456a8a9f10be2aa45088955081a2d245eb821d20150496104805e823f12cc25a8bec82370c244e689d717f623344a7900b049a040419740f5977e2ef46b48bc481df37ec5db8bc30c6e2e62075cd070f3901060d280a8807f3ea47d3403d897e125c27b403b80960e34267801505fe44ac75e8ee9037200ec02c82b105460abc102825508be06640d185fb02460384853803d0e5e138c26c403d89ee202c3c2403b8096005417f838d22563af4115803b0372017c108803d007e12fc24b84f7008211b422f81a302ee048a020c815197100f61c680c719c900ee02d805d0b2e0844250893305c213da00cc38d009629ac1364015886e00541c6804b025233a42eb8773019206e401d803d01de03ac02080f5008200f400a87730372012c1c6812901ae1d6c1c384cf003240ea07ac1251f9e13e418185390c4a017a020c01500960e3409480c900761dcc0dc803d01de03ac09280150ee6012c1c681290192175c01d803d037203bc0758041097e11cc00c897905e63f3c056826d04063be416a805f0a7a1e1a075c5df097a2a9a01ec03b002a43ac01e85d700961d6c26184fb0b16017c10182f91d7900f604180150ee606e41c6804b174e1dbc41b8de30daa114c54d89dc807700f400a804b071a04a406b8ce9007639842b685630e6a1d9c3b6875b0ede176c27a847717a62f645cb8bdf17963f146c7403b802a1dcc0dc804b071a04a40648ce9015203bc825804b071a00543b981b901de33a405485d7007603aa077c1f90a0a005a075c04b071a005409480c901ae20fc42180eb0ede272a075c11b207500ee054801f003225e441f883b106a1a9401d80ad224a1f8a054cd9d0d4d00f601e80150bae1dcc1f480a90886386a054c0150ee6012c1c681290192035c2eb80a912e206e425d801912f20bcc25e84bf07d20464449889d108900f6025838d002a04a406480d70bae02a44b883e919d200f402f8203229100f624984f909ea1db42c58fb10a7621ca00ac38d002a0d8c1f48cd30676044412f845506ba03cc07780eb002a1dbc2ed84370bae053c07a838d009620ec12182f305b6099408f81f900be00f424985dd8a1e2baa121c243086613041e983bb05020a2402f803d092638f22ebc38d01a613ce0df8e2886c70d7400a87670ede03ac3b6883b22e90d7600a81258ede2e9a076d12706c616e2054c1f907d2452200ac0eb086e) (ReplayFast.packedGroup 6 0x7ec8d640cda10e22bc56885ed0db2036c8b1838d1c5102be3d080df019e02bc06685170efe075400b82311b3a078410081fb22c5075606687ad2119033605787ad087a033c06681d504c21a4c43542619f02005a0eac0af0fbe304c00b40cd850a0f02057c0df0f5a10f4057807903aa3fa2057c7ad192e037c3d480cf0f561e340a0843d0c5a1a5c6ce86910d06210413080cd015e03ec0e08ad102fa10741df8bdf153a2f82130cbdf16562f845ae8b4508020f1454e40df8f5a10f406f801b1bc6073206fcc9704c2037c419803901b213e2130c7ad0f5619ec27c81cc81bf1eb421e8c970c5a1a4441b8833007228d427c8c9702e202c43d6843d233e033c3d587a90f421e3406f8f890bea036c37088a9163208ce0f982e11751033e3d68c97028608cc13081cd21720d5c51a84f91bc6033c7be8da484c336745f0826115ba1a5c3498c9702861eb421e89cb0c621eac1ba90c70f521a0c4438b7495bb098434187ab0f1a11e41ab8bc1172e40145058c571b3a2f8443f83ff100a2dca448cca706ea272a443c78d0efe0ef41dd83ff18010d5e1308c9702861eb41ab44798f522f7a1abd0b90c62329c3bf83bd07763b940d385010baa02a2130cc97028609846d2817b0c59098664b814318d21eb43d48c2315ba01e4771817904c108ce64b81430f5a221c3bf86330f5a221c3be8c9702861eac1ee83751b3a387c4e58c7b06ae329c2b68cfb08f22d3c2148233070a1c243998844910f3ee444843579b3a3c0c3d58c9707ba460c4438179067a0d5c2184add9846145c319816f0296017c28380789573071430086d8953f05e46d8866101a20a8c54f4a558a86116422b8175055a017a2ebc49700f10b4616890f0871712445ec42eb81aa198c2e64243906a0e440e28b910bae0baa0cbc0d7071601445fb8197106a1d342528c951c4a0cfa0cbcbd1071617f46ae81970486446c07e496b94ce25aa4f3c63b1bf525ae53a8f610f05226618486e306d21cec76a42498e760874495895313b6287412481911e6a279c0454883843a0da439d8e6a9027287443f421184220f846088db110d91ee665a832a812b1dac1c78f2f114e0bfc2fc872f01060252394c3890bfa035c7e991810e520cfa0fbc1f704dd1d4e7a0870483e707cc59942db85b608da304c6ab005622241778b4d1dd22d4a233c7652241111e2008f6687e72cc4832802b15be147a107d133088e1cb488341f39c622c62048cf99012220d46388b8a81233e64112896b07e61d4c41b8f9915721da444c8add03e620d41c880911b5621b459886351672119c5938d0f163507ce56e896b106e3e642d88ab907e61da43a9876b1f22204c44181f316620c241078dab163618d482e41f39f220fcc3b587530ed22ae44b5881315ba1b8c7cc889914aa3e441f98769157225ac2d881f312ea319c46586090f722b724b5cecb1f31204e5e38b25170119be3378c628f7316c4244896b16f62e5458d40918f72204c631809108bd2cd66148782964b2c9c5858cff15d92ae60f98ab9161320d42294ab99f32226474344679f322264743846694ab18d4741446787e61d4c4188f9914aa2c24233876b15712c265d5840116a12a6654c8b9a95732c0c1b48f789507112c0dc8e5722f929563d18daa88cf2b747cc83f30ed21d4c3b58953139e269c233820f1b562e2c31a878d160616dc66884891701119e56e83f312a6273c52a8c8d134e3e643b58899044a3a0c52f8b8b173e18d41df8ab916a22c0c60c8a83186a39c42db8e8506d2119c7904add9f2217ba0f9c3f30ea622640f9803891072c5457c8b3715ba33fc59a43f38f460fca241c0af00f10fce44c886d10de3e7402e851d16fe19bc33286730a7620741f99039106e20c441a8833174601d444c886d0cca19bc7348bf1083a1f0c4418a1f0ce6114c7c88c651f1e2e8220acc0b067d0fce44c881d0f8620d422988311cd20efc31a8f9107e636ac17f8bab106a20cc5d18837082a2c945848b57167e0da410e84011a7a399a20ac837166220d43718975123626844658945143a220c54c8c67150600a42418b1f16062ae45a88b3906d23adc60c8f2087e705ec272841507e53e7641a889910de318c5b34acd96622b345b74ad595aa21b27c8c75d11322b8a1efc3df1dae0eec055816b153d3dce859805b02ea419a7b7c1c51156117a6dec75f1b793d6e410844d103937a62a18de89e93024c16683b49e7b0bdc8964ae5865216ea556c1c50c021b824b5caad15c91b563d48a4b12d61b5279dc36d1e3f08746774f0f8ad63b9a746c89d07d23a0c7468e1a9e0f34ec6a24ee98d0a3ae276ec70f0936017a769c1a701513b2e3d18bf09d3f21b474f886e8dab1b544394eb3819a01e2755c7bf156d137e26f91429d4b037419e4e9188b2117c16880929d1b0e145a74e5f8a7e277250cca1910f5053e2c1814e9cb705b46b74e578fae1f644e54e4fa11a3e02721cc290a7e302c38a4431810210c24a8c36912a1390645c8481181125461848cd112a230725fec31117fa399a71ec7850ad61e2229bc7850f1614dc28d4e038a7e173a5e8c5fd0716035c0944415906a2d9c0e68f6b1ba6073431a867700ea22744198dab0a860f6487183ff082a103c1c7867902ea117c17f8bd1106a39a47018a1f1c7721fc5d54e0380ea2ce47018b1f0b4a)) (q (ReplayFast.packedGroup 6 0x51c01a80ed17622e4c5ac907b218e284474889a907223bfc5764147964233642068b1c81db050407687c5092103b623c88a910fa366450f8a1d0c6a2554506843901da180c26d8a5719f103d606d88310f5200dc3d080f502832f8c5968bd5168e2c446c3835681eb20c43d487a106f6036c00b80370f1a00ac0a780f510fe287c50e8a2112aa28344f8814116462ef459e8b0706123aa20a0cddd17662ec47cf8b7a81eb005c7b640db83ba20c43d48017006e1eb464b87ab0f421e341ff825505a2036c0a0802b0926431c6eb8f491d8a0f448c7846f029e03d40a3884b08a903d62cf80ef0f1a06ac0b481b70d420a1c3be883d0ae61a0c07a885f17b62f545c38eb9178503d65058a1518ae271c35a80f4829f053c5f1414181b60b84168825507fe07744188037192e1ea43d0878d115220d40e1814705b6461c0a041478f5a1eac3d090c71bae116c76280931cf60b348c7878a81b70b84168825507fe07744188037002e1eb464b87ab0f521e843c680db218e3d246e6885481b70ffc271820f0926070c748885510ae024c04180db1ee61b84341863505b6050466b8146841f138c1df872d02e60bbc22e836710ae083c07783f305b5083e10786e10ac61b6a177c37b05c6024c041807f01b60bbc37088530bd61aa2177c88919620bbc66d82da85c31e84168837b00a209541ff81dd106200dc00b87ad192e1eac3d4878d092206fc1c882e1085e138c49f845905c60efc0bb8011111232c466d918c89c722a4249c0ef005632c43048b54885f0e4486388471d210b860ee8391192e06fc168805104aa0ffc3d48017106200dc3d687ab0f421b3441a867701de39a422982e1218e10bc22a8de501260b3435042e1953222248c68cdf028d0b463b183ff03ba00dc3d0883505a2461c81c42d1992e1eac8638dd7076e3b1409f85d684ab30bc0ee88310f52005c01b8c9702a61eac3d0878d06f611e416888891b3e28045098a0b13e2315c0a38255032621e4170840116862a1c51b8a771c5a2d52168c7a10f56325c0ee8479106200dc00b81530f521e341684479915219b42fa8439838628ba168c37b05a22f6c5f18bd5176e361c5c3843917850b461ce837b029e0b445948b2119b22c6c59184398d0a286469242d186f610e45838b0d05a22bfa21cc37b09220e1c5d68a89149a2b045de8b3d16fa1f1420384090872190c23c8c0917d6074c69d830288f30b9c1e58cda8873101c42f8aa91ab2284c2bf854d13e22a1c604438785a22e045bd87c513cd0b46168863b1ed50b462c1885f1552285443c9028829f2f745978b131712138c0a78bc483bb20c45bb87a910621e343d08017006e0774168838716ea10745b883ff16de2da43e289e716d62d9c64b866d0f5a3c046eb8de2870f2ddc5598b6f16322bf4599835786120da478f42d186f62dc41688b7716ea2acc5b483871b310b461ab8b7516ee2dbc5b487c516ca2bf45998b63070e41ec10e8aa91422134c6a441dd8f4220c43d48037002e1e3461781dd08ee2dc4168835796ea2c645bb8b6f0f8a2da45b28a7b14762bf45998479070e41ec39f8407061208741b48d5915f62aa450886eb0dd215344d48955117216f404c900a85a31e843d48831185e2dc400b878d06ad07763d08b710f421ea401b8831192e1e3400b8c2f05a21d8c762871303ba10e41ff8e5b092510e63c687a9002e0d5a168c2ef16ee2dd4458841d08722184168913514161f14445447996d216945b2443d8cda378a217c17d226e048a1e0cae115fa0db45994037906200da1aec20103c10d5e5bb8b6f0f8a21f450e8a0d16ea2da483d8b6481db2c44580907b160900de7cc80371d461eac1ee87a9002e325c3d0878d18fa0e146818435067a072405888a901de20d473480ed1422287c42f835c85c32c1c3428b04820308744aa892d06da0934080835085b72f8c5af8bd516222bcc5078b470622361c79d42d19566366201bcc97006e3b8c0bc833d070a3e6201bc017192e1eac3d487a10f1a00dc80f8fb70e1a346421a8ea3106e20d47cc90dd039222a45d48bab01de39a422980cf028e337c54c41c988be0b4422c40cfa2ce03bc66b40379d4620dc41a8367070a1e845bb841d22ce287c4aa8f78802f325c00b8037019e0b6c0e48df9066a036438685cd10a20cfa16dc833019f294c067426187fe1162067c78d0f42325c0678017006e11e47c68d9d17a62f645f08b5d17822d143e28bf3143a288450689f1200a2e5c19a84a31fc22e12118c6491a2d05065b08b9b15ea2c4c597836f017e34ca01bc07b0f420e2c6ce87a9002e033c64b8141006e0bac0eac5fd1e4905060a08d9d0f52005c0678037807200dc5cb8bdf17c22d745e98bc116561f1432483c519d505066ce87a90f42005c06787ad192e1e3485c8141115a2f7c5f08b5d17a6458c59587c52032282c5b98c5710f62fcc43e8683168a0ffc316837702d232420a0c835174636745d58ba916a21f147c48141143a288450689f1203210bc7f08b1a828321ec5f986831f0e3ab2066c43d1c9d005e00b80df174d005e3d6843d192e206c34880170c5a1464057c14100f1005e06f80af0f5a10f40678d9d192e1eac3d487a110361a448cf908d0efe18b400b867b02da05a484388af108603340ea82310402458a118c1e123160b6c873889683ab) (q (ReplayFast.packedGroup 6 0x28341e285fd17263b445d845fd86161b8c58489a089db3cbc3b5838f05fe17f42fc84ec94ef24e44dc49e18162278419840338de600ca295c52d0a562192293c0431dda3bd4294852710c9295e4518e8694a70bdc45581c51ede117477190808e53017402c867e8c4b1dac394804f0c49293e7eb85b6949b03841dd4a3b9b3a3c4a51bc74b0bb528d60a48c20945f1d5c2ed43c3878626e22b5c5e3223628cc2e78a8d009a01e402f84bd0ad5286615b8482941f104416c8511100928065068ff6912322447d649f39f0202a431549d18e9e176a2abc4b70aa2155c30c48ef8cae0524459c6970c5922c600f81c6915f0abc0bb805e912307ec102805f015e1d62272c83309ca0f047aa8f1090071e644e890aa89cb0f047468835106630321e0c1cd0782200c3b183851b4620cc04387110e1e0824250849721ba139402f480390661d8c04388029103335483d43c187822202446c833006d0f0641b8833078110c62ca84a109f90f0604387630e221c3c1048201115e128402f849708620f041ee80fd076d0f0644683c11e22224417748af80723b9c5504891883a2bf45998b6f15662b12446c763110220cc04380390e221c3c2508497207e071c6058f5301063b9a440c8330ec6021c01c88038e221c3c50184a1092e071a358caaf0f52302c3878ee70942125c0418f53038d15ae29d84f48a03035c28044e59d66091220dc41b0d6112b644c89da87c73ecc3f343af819617321bfc1bd1a1505ee3668391038a117422c91330556017c0bd81770dc200442788050838f1e143c4856b0a35070677e81bb9ca21f9a0d0c3e3007104862ff8833106a3f3a08ec769114a166c0d0811d00ba1504272411d834204740e385ff0ed2229442c859b06fe2b1c36b812103760704730879d139611bc671893309590dfe0d0811d0bfe1da44528859038e0dfc722859b012220c4419883500721cb433f80590382139436f87a1095a200c00f8e39010638d421883ae90071a0c22986a900fe387c8808b770f86200a0d0ccbf114a166c2ff876910b2071c63f81210dbe15b434186e1023a0dfc7228831106620d401c8deb2072114c354801f00fe069c0d08ec522021f0c401888d0f4a3eba401c41d159a220208ec1c70bfe1da445288590b36200c2e7811d18fd200e4528769106a20cc0e385ff10b2166c4188495093e22443ce811d024213e487786df1006225e041807f0d51200e8808c8f0a36340440182a10f11224656480830ade44020e3c59b114a1da42ff804d106620d40e3488d8b36229467183af104d222e1e28d6491131f4c3c24887912205246124501867e0824280833c90e303140038c1a90af140c30c43f187e20fbe6d883ef10ad0fc64388c0701b20fc47d14871910e21c438a833910e5221e2e88871894a468a42bcdb10412215c1a0486b893a1c5242bcdb1041219d460385c70e29215631d888c8f931f24673485380be428c36b85390b9120f61df83c5076a0bba1b0c2df06c1206e0de89ca89b7136c56d836d162902d631f80b483bb07746b5480d914a17d442c47ef8c7e00223c9c00f1aa9065e41b83f30ed6065a3c5c30903de2264124477d819604a2162c4bd092a0b1239bc8ab05fe166c839471d8c8a383a353c061214519ee851865a8cef06f4455880d0b32342a338c2fd214519ae6728820882f105c20c89ca8c1322ac86e845908ae070c2f5c2fd00bd068e46b81a303e21c122ebccb70f9e3ad22cfc7510bb515ce1778b5c8ac707a438045538f9e313a271c1c511562e620ecc27703b1134e85185d289271c446b38209040210f223cc1db0415119e39f842f983a20ac6a2440d83c61f1a1f9c5fd1fb90f462fa8f2f1f8201441214387913619ac2fa85c910e21a9c436436390561c741a8425583d209541644357838a0de422e41378cc24544459406f8b4a186c30c8553026e01bc28142ef906a2d42170c27711d50b6e3448fe68013269c0048ec685a30c3c05c832e84ab20a4416814c8483293c37f86fd03d239020c9c18d03264622107d01903bb35ec7ef41b78bc642420b9cf1d019505a626985b6829f0d8c2dc414b8e72312208dc36d0235051e3ec8670828b367458b4141803e119a09fc7370f25034639b89f280433674010407981a201e207ec13f00f103de0a2807881eb03dc03c40c7818e01e2065c0cb00f10326064807881c3052c03c40ab815601e204bc09700f1007600e80e08037006c07e40ed81aa19b466e40db80962f9a01bc0170f521e843c68037010e036c41a80ed17521d9407a86cd16cd03d65c58b9d15ce376405f8b1e81db03bc4188e691752217c5058c57174a2a9c5d540db906a021c06d8c970f561e84076847916cd03b65cf87a9002e20c45d48e690f1a2e7431d8ddd1416285462b89c70d662eac04380db002e1e843c6916710f62e943f7838681b71d9460a40cf82e605a46d24087906e1ea400b8831006e1e843c680db01da050461780870f1a1e8400b80370f5220c40ee80db01da050407a8835019d03d6454883511de0d9c6178491028e03d459d8b37029e2d0207ac30901ea2e2c5d1814f8c7e1f146cc40f5960a09045d840ed81b6077441887a9002e00dc3d68c970f561e843c680f508f20504076808797ae2cbc5dc8b1316922e6c31f830906d2217c0438c1c81db050423c81c31152) (ReplayFast.packedGroup 6 0x2c3c3b0876d0eae2f2c5c28bd303e207a46cb86e31342347c5658e9514ed0736001809f05262ed439a8947191a28341e2830b03de0dbc5e58e070af61d7c3a581cd170a2f4c295864300862194294852303ca12d434587cf0aba261c26b41e58006027c1498c8d06160f140f78bcb141a2ed44a3836f1c0e15ec0e681eb004e2a5c0f2874b17a6365c45e893912c226e409988b7133222e43af8b85008614ac39a86ab00623dc46b9828b1fbe0ae41278931131e149a149ca37145e17145e541cd952e009c0f78e9917961d2c6cb8bd282cb22ac2c981650006020404f80270062251c50683c52032218c3c6852f053a07345da864518a6395c0f7882305fe2c3a0e6c78d1c5e176a0b2c5931156283480c878d0fae2072062c1c5018a3dba07ac2ff082e11741d781bd0e6e272c02789c8818b164c71988251c6a3b8c400409f991a0c2c1e28331004a00c44a38a0d2032218c2978165013e1bbc629830b12c228347bb8d9d000628c45f0409f991a0c2c1e28331141a218c0b28635203214bc3c682c3016200946c98003128e25840e685b3013e0a4c062836b06de2f2c5cb8b4516e62c3c1a588df127a02a44dc800b01ea18447318ca5174d03d648b88d6815323044868635025e185c32a8139176a1aac0bf84230c5a329c83c80a9139603d44bc4293941a0f1443190190a5e36744a38961061623c447a890711820d2c1498f77179e0ea4202861702710736646830b078a0cc4506886302ca406429780250006251c4d081cd01662a5c5e58d07218507361858c8d078a0cc40018bcb141a0f144318165203214bc012894712c20c2c1a582c91182237c48688f5127a21c44dc863f03990b0e018800317b100c60018c8d141a0f1418588630062184416183310162398c1fe8ba6858700c44b08a0d078a000c6ce87e919e2218c80c852f128e191401388df127a0b0c30b892306160c641ce89a1006608ec8b14031873a0c6450680031b3a1fa480c878d0f1e0f144318635006216c42978cf1128e2584646830b14ba2ed45e5916308462bbc2cf87110e1e27840f184a51e4e0cc444881651182237c32a88f5127a1aac43880ff0baa1832018ca0d128e000c52e8d9d0fd22e5c5428935120e3fdc5f084bb078a218c80c8961191a0c2c0188571066216cc05c81cd1342100c1d24571804e283480c878f078a218c2978cf1128e258418588c111be026c4868923127a26840fa82c3014a07448cc41cd941a3fdc1e288632032258418585b30172268409c818b0399100e201840514e627da0e6cfdf22a6073453944bb941a0f140018e7310c5051e50683c510c6191480c852f128e25841858147097513b67a18fde85870f1418583a51e320b0c7a144bb813626821fec635194a33a21d7c457226624fa145ca9714ba2fb20f9c7611f8d051e30b8acb03a23c62077c5831c25026e14e90ff0065003e2528b82800740e46468a0d078a0c2c07780030bea1d140018147115203bc41b809b0bea21dc4b08a0d10b60c641b388591066003c68484011fbe12441388a71203218d43c687890f0a34dc3c98f0e801f17d4454836710b220dc617876500a2090c0074147813603bc00185f5191a28341e2831916e24064431878f0f1a18d45b68f1d028e00d43b288370e2207cc0fd83ae828f0c6461e81e30e221d94363409b9f32000c07788330bea251c4b08c8d078a0c2c18c88371e5e0f440078c3d065a078c0588ac3028e28e41fe8baf05162a2c548809b1b710ff62fa875d1a9630c2145cd970f8e2f1a04dcc8d106e17d479783d1001e0cb404d815703c631145068e990c8621943c68ea10bdd051e64683c50616003c1968c3d188a251c4b08a0d15f22b645368b0b160a36e420080b31b2e3f7c14781d11d2a22dc321891f10ca1e640fa400f8632136c57c836b15b1000e7858003001e1034001800f01de0f146468d93106a0c2c19880250dde283443190190a5e384462887e90b6221dc4a3896118a60a347bb8293080a10041d4812f013604e448588f3018a0dbc73a875d0eb220dc5998df515f1003e50683c510c640642978e1100061fa44a389610616003c5288c531eee100473f400f941a40641e288630a5e3844628800301de251c1a5800f14922da446f88c1127a23d40a381e303de13b458241478b62258464683c50616364c198887106d639d2007ca0d20320f1443186350f1a000c0778c8d06160e7421184bb066202c42e88da10b9a003c2fc84a914ce051c447805b00ba27cc84e8f810ae23fe414583fc8977283480c83c510c618d4077834b0a5e3844628894712c20c2c0f1802703de07a437988df118224f448689b9025e18b434185fd106e12ea2fec4010d5a3f7c052827489772ccc2768af884b70dac25d8d0480072834001825b092109d67a181cd80da04e2001cf0b106628341e2887710c618d480c878d01de3234185839d18a207340018765106a2e744f085d1094a127444887111942206480141cd941a0f1443b88630c9e31444a38961178e29445e48d7f19e234444838935106e0f141ce8b3f1e9e36e42008a1f1eca3f7c4aa90690442088c13a40ef839a20cc4a38c8d141a17f453d8b8d175e2ec45b480ef0d462ba44458e748d4729245c688370d9a20d459d875d08a61a8c5d940ef90b603bc6b54a7b9ba228341e28ed08bfb)))) (q (q (ReplayFast.packedGroup 6 0x8d62e28835106600842ea85db217217744f9862b0f0608d42c38e388bbb17142ed913b106a20cc01090b919fa20c478885d505de10040528f5714ce165c546833501aa2124426802b1222207404a86830f1a2dd484b8a9c8bb71e9c50287851eae0a8441188471041175641a883300421b0c1828a2d2276050c318888702ee165a2e2c0a5106620c42cfc8351819144e41a8833004220c42cf805d0a22427486d814513e632842b68541185a174428980aa8b3f20c441a8833100a104420989cb14ca145c8d940a5906a20cc01080910cc202944248efb14ce051431887b114d1025604a8f2f071e0bfc3ec85f90e5d165e2e885cd0bf2299a2c3c01f1ec115c6448820503f60104314805f1bc2120a066ca030199084638784a5093a033641a8833038e1e142ae8e570422161c0664261906e15c2122c75d1266359a08ec1cb1f8204720b8c8a70ed20e144188f111b7a410c66f90dd00be21fc122817104c115ee452875d072a15c6301805104863e622aec657004115661e98d288a63428c652425984b22d72297cbe116ba2f4c5e58b450dc61ab2295cbe517b22f4c5e58b0f17c22d143e2821d0802428225ac1c50be212d47c14527837203cc0934523819213b615b812689af032419e42cd859a320a265c94710c6004c1e744bb8942177225ac59b20ea294c244c6990d36272a21eceb1152d10161c08c550ec2081c1f38c30800b178c00241a1928e18ec6ee88630c32186c14f852302b2314a01cc0390bea226c0d0425f914a00e432b84f90bea166c563825f02e20a0c4ec43a5815e120a139c7350e1e2f92134c289050203dc09d850f00bd09463d18091114231045958273074a09a4128886e874b1e8c450886f0fa61e8c3c188a11852318a139c7a3114231040488bcb10da310c5718c630ec214d472f426981221e8c4508b8510de02444508e87172e12245e986e30f46310459587e907b22d743dd830b080a1694139826905fe246c58789cd1aa109ce04883d916ba1fa463187bb080a22847438b970b4a1e8c6208b2b061612245e986e30b323f146334269928e02441ec8b5d0fd2318c3dd840511423a1c5cb85a50f463104595830b0a3a0efc5e9873909121b8c52e8a9704d245f45f087c31d0a246c41789db139a259c2a9871f0e421c0425981cf03e23a545a58f710749094663188a10f4602442cb87b317960944587876d1f3509a663188a10f461f5459a425183de09a404888a11d0e2e5c3f487bb080a16941ec8b5d06160efc5d3891b128a0cac3658c630b2e02441ec8b5d06160efc4508e87172e1e8c139833115e202c42f88a8304a109a645080911a1a1b8c5e987550f463f1c1344405976602445da400385de101450e8003175110165f98b3884571134136826f045642d2011c947004631b4024440397fe1e121fec59313950ebe334806887530bfc1c68fcc87270f648188de910dd0dbe3b3909086b703f402f432d8bee43bc180c0d51b1d0b263b08caa858730bc1e042a7817e33d2149c4950b910a3e3d0888884eb2abc13a8eab0f521c3c60586b10a66463c6d891a284eb2a4c1ad42698fa61e8c3c28783103e207453c82cd0a620c046318a5e84b71a2c5ce4217857a0ba2108d1a5116507de7ec91b70fc107ae5378217193e156425b41e59dbe1ad20e8c1bd0d9e395c8ae41cd87063dba0c9c01707760a9c6154165802e2744656415b8286221a0a3c0370e2103d63878711094a07ec102843d00bd02a63b7839305d6012c06581f700bd02961088db4813f000c6ce8be10063000c5b980310152027c013894712c228341e2901910c60a7429780f502b63f7c0e88fab141a40641e288630a5e027c14e8027128e236c0018a970616026c0a380a51341056e0018a3081eb000c0188bd912c232341e2885b06160c641ce81530c9e056c7008bc1074a0d9c45581c507fe132a052c09f141a406414e83c510c614bc4a3802711be24f4460890d12c20c2c4dc80a5027201b40c584ec815300c40018bd9141a000c07a9019078a218c2978635013e0a743c6802703c636744a3896106162bc47318bc10c220a4c7608e11172e237c49e8165161e026c17f89a103262d141bb826f04ce013c1148f2b179607a421189b9012e02a20c9c09f004e283480c83c510c614bc14e894711822434001896106320e746dc80a502723d940c9825a82cb0c6411d802a81eb027c0188003128e0f1418581cd01ea2bc450681e303de2f2c646827306de15ec70381651ada21943218bb50f423eb20b2c1ef179607ac54b86ab004e078c5068e9902ca1954629886482cb365c7788bd281eb000c57881cd02ca216c18c839d161e03d45a2836b03c903d6455837701e907960018af1191a0f14185832d017e15ec7038a97039a0594355809f004e251c4b08a0d168a36e42008fdf03a20a3c0f2886504d2236c32a8921117a185c0fa86e5134109a650683c50616251c001809f02ca07346468af11c0e15ec19680bf172e25845a28db908023f7c0e8828f03ca219431a80b10a3a190c134890b127209d2134ca97004e248445e81f508c21bbc85241e5961e0bfc54b88ab03c61e347e38737009e09a477c817f03ca1e643888bca83cb009c46088db0136243445e89a10b5604e20e6c735013e009c001894712c2273c1e2830b152e2bc41498bb5039a) (ReplayFast.packedGroup 6 0x1dac1c4880c8237051c41a883702360f445b3411b906a20cc5d1811b21460a340a385f5070d04863b4859b0f3a371c2b78120870f20d45d08b1f15ce2d9c67e836b106a20c43f48f111e5e1534581411b828e17d467e8835106e20cc2e4847717462e845b38b1f07a23cbc5738b03043a07bc39d811b1e1103d68518abd00bd00de01b80f4828f3e6441a8833070e15dc1b3884f070a0e3c1c8859f174620d44188f110b2e20cc41a88311e2230bc5818cfd043a0dec5d48b7915ce2c7c021830919de0ffc0a381e31406093441e87e51255051e41981468aef15dc2cfc833106a20c41c38c0c8aef15dc11d88a90bea20d441b8833185e00dc0288243174630bc42c8735000633f44188f11106a08742cf8a45173a2e945bc8ae70d1a1f141b680430baa173c390896f105633bc1ff84070802047c17780e506c632244ab81e3125e1c5412784a505c6431c22b45cf99fa20c478889e313be23344ad8a21049a093c815887d03c60b8c17783ff0b9d175667e821d10623c443928db313c60ffc20088cd05de093412781e305c6173e38a84570b8b1294863459f985e33f44188f11106a16762c385978f8a2e922c3c21d10f6287c4aa8d390e4225bc392882b148a2de4573836d19de039c1b1840701ca047a2bbc835160620c441985f511520e1c42c87650b3d0a2e4a3828a8137251c04d4571928e314a2aec9471cf110f621e89470fdd068e4a381a28a9b10f43c54513887a251c3e44241928e10f41204249887a0922205c43d128e102a004c43d128e002227cc947177d13ae21e89470d79047e21e8947023d075e21e894703ad02d621e89470169133621e8947198112ae21e894714b5124e4a38a8488c7251c46c4423928e44521e7c947079d0c5e4a3843d062d022e21e808a872f251c21e839687f310f44a38e94874f10f44a3890e874b251c85e4335928e42ea17dc43d15950b5621e8576855f10f44a38462855b10f42a642ab928e1faa152c43d12990a8621e8e9684c3251c21e8a2884bf251c21e8e9c846f251c32a4089887a022211ac43d1cb908ce21e8e8a801b10f400641ff887a22e20f0c43d128e2aea0e0c43d117906ee21e88b6832710f44a38bea823b10f44a388e681bf251c21e88e2819b10f44a388c2815710f44a388dc80e710f44a380728153251c46040a5928e237a02bc94700ad01064a388da8073251c6044035928e235a010c43d1169005e4a38bee800720d44198021000635542ae803910623c4400b8041006a02940a28a67013a3d52052c0410006005c41988350aba467c01085f51aaa00e441885410f820acc05287e70ef60b7c8bf8db6814b000c00b88330072010441a80211aaa15043e082ad05661e344188035014a313427c80b10bea157441b896b14ea02740548f85110e08ca052c835106600842fa8d551ab60e2405285410fc63eda052c389106a20cc01085f51ab6005c2ae919f09f200e441887930846051444280790a2207e454d8fbb03760fe201ac0410006005c41988350aba467c01085f51aaa13e401c8831006a356c0528423028a01e4288805f03fa0702052c8311066150402f82b305620cec1c283a6806b01040018017106620d42ae919f0042355427c803910623c44626803505de23bc4e582871dca02942a0805f0566064c8bf8f3905be2982052c833106a15748cf802111de272c143801709f200e44188423028a41f47d98a0f0f0a144416a88af037602aa020c003002e20cc41a855d233e00842fa8d5509f220c47888837185e037c25584a501ea3eb42498051140622bc3c287e71f660bbc598803515ee090c58c4017906a20cc01085f51aaa157400b80df09563c7425287c701ea124c0664017906a20cc01085f5002e072c3b5880d04be0e245044017802e04741304017906a20cc0108d550aba467c56485f5009a1e745048a671ab63e0472b8e4a800720d45b388351066008400185f9008230bc4188e77002e029401582ef218e07842e68513110e3e143b483f283c320d44198021000617e402080171cee30bc41880a500560bbc8638a3522fe10444e5851707fe33f478886351bf242e42758acf060e31343e1878d1b322f545e689511621029673b8835106600840018c2f1062025460640418cbe321a00bc8311cee20cc41a8021000630bc2fc83851d1e3032001c003106a20cc01080171f5a029485c84231e0a27cc288805f03c2036410083a5015e01043ac41e1906a20cc0108003002e029485c8f0513e614442118fad0ae2017c418820b197a46d40a18ed31add029600180171f5a20c41028209054607fc1578c03149a32f2001c8351066008441888370b8a08d43eb84cd000601743d3859d014a27cc183878920c20bbc6058bff054a0a840f0805100561d341a08eef140e01e20f0c76b104e212c13340a58b8a08d472b87c3014a20c478888350f0207840a483bd07760ffc0d383bf0c5a18d48038ba883c308d43c08a670a3217143eb800300ba16743d387d90f86029441a8833004233f44188f1105de2fcc50e8a0d055617242e7863503c200ac04a8a7e83c320d44198021106e01e40fe81e1046e0e2431242ab906221244268851104e0bec15482ab067600aa001c5c5046a395c3e180a5106a20cc01088311e2220dc85c8f810a22299c3c0859700be0cd47728003163d)) (q (ReplayFast.packedGroup 6 0x303404a8a0d0722133c5ce8a4519fa3ccc617809116f22c7c39e85831d860c247088cf115d61adc3ca855d00da06141b484628013025401b80ff106a01d45d480110006133c5ce87e91f8200240cb80bd163d00265228009171502f604a803701fe20cc41a8ba319fa3ccc1f98f2f0eba2c0c44c8ba0812b00dc1c8883500ea2ea44188f110022000c267883317462e747348cfd143a341443f887b05de0ffc3e187c50922229c7e08095077e431c1eb88630f4a392c50584ff1eae14cc29a89731eb6186442685c908a502566dd828114fa0edc22c8e210372392c69a805e806f20d44188f110022000c7348cfd017a2c7c1c28095114e00dc50e8d0510fe0bbc1ff83d3102e0eda04ac83500ea20c47888011173e000c2678833174639a45d28c0d1d723a8c1618b78806f283441a80bd163e0e1403a8ba91062004400184cf1cd220cc06b80950bf2114c5c58171006e34c204ac0d7106a02f458f838500ea2ea44188f110022000c2678833174639a467e8b790c0e31f41228ba110be218c39c878d077e025419d8b0321ca36042c340d7914e20d405e8b1f070a01d45d488311e22004400184cf10662e8c7348cfd1e5e3a3c42c8b030e6a1d742c387c310be218c3c683bf14d61e1205ec83515ce01d45d4883100222e7c001883317462e7467e831906d602f406b89a7141a2e5442a8b8b185e17e41c38c0c81af20c4788883500062e740088b9f00ea2ea467e844705de20cc5d18e69106e287443f887b07fe1f0c3e28e7d14fa2e9411c88a70ed2035c797897105fe13bc41240d7906a20cc5d188311e22000c03a8ba900222e7c7348a1d10f61f145d28b9d19fa111c17787c310fe0ffc6dd83090632133c5818a030f8e2e840f787b90796092205ec8311e2220d40018b9d00222e7c03a8ba919fa111c1778ae706d60c2418c84cf10662e8c5228e6916f23ae45d280ad10f61f0c73e8305017a3cbc1058b030f8e010c3a080371742106c0f788831716354c49540bd90623c4441a8003173a00445cf8075175233f422382ef1cd229144198ba3099e2b9c5bc80ad10f61f0c43f83ff1b7609c475c8ba5060a39f470582cb196e04741b58309063221244268607012a333c1058b0305c61f1c10e80430e82093c01b8ba1125626840f788eb05f502b61b58309143e28745118955141a271c073885510c60b5404ec4071c1a088c67740919fa63a4c06b8e03216101d641a8cfd01220c2418882ef00ea2c7a048cf99106a000c04890d108a50246056809110623c4441a8833013a459424840ad913a33f44188f1107fe10041c982ee813b20c441a8003002239a47889057013a20cc05690d11be62e4a056c89d106a2e2c05e86731b62318c3df886e813b227404e80ad017b444443640ad8b6222740018011111a3a7c6d58e42813b20d4419803798b22e8a008cf99044a20d467e80bd1f2e02740088b1f06122de43a08833106e20d44188cfd000602f47cb809d002208ec02881471e2200dc0e58ba909b6046c0568ae719fa087411d88350006114c5bc8ce1081a107a056c0ad1e21046e10e845304b629145ce8b79163e2b9c31f868d061202fc02188fb0b7203941d389a4815b08ec1bd859c8023027411d80bd1062000c7cc88a9106a00dc2ff80ad07221b340e28fc11bce00442788aad0dbe1ca444b8e91012635c4396845d226614d41d6878880233e640568fc1038a0e442ff809d047602f44548037106a20dc5c88011033237940bd845d059a0ef2056c09d04763e6401b8831106a20cc02680ad07823032056c5ff11521da42cd8f310f3a0484141856d08a21b7a04ec0371ba620d40018b9d1f3220d4056809d160502b605e8835163e02f47cc803719fa20c441a883710662ea4581838f023605043b286cd009e2b9c05680bf03c63b1c62e89f8823733b460640bd817a20c401b8f990236076c02881470396000c41a845319fa20cc5ce8ba316f22b9c5d48b030c7e0db40218741043a08440f1824d1256273c4d385b7147e11dc0a7424398762fec21742119f3220d4001803708a620dc3e38d0317423194687414f9e8e2e8205ec831006e3e6408d81db00a2051c0e58319000620d42298cfd1e2220cc1bd8b0304222e8c5d4821d148a2e745bc8ba515ce18fc3e2836d0086053c4d4892d12aa34e47638ff5049e119c39280bd05ce0b94155414f86da27bc5088a1f150e218c5f984cb02be02f40a74211906620d44188f1103b600dc7cc811b00a2051c581837b19fa16745d141479f3220dc0a341db9d4620c47cc88351066076c7978c0c83b73a8c41880371f32046c41a883710662134301804f181a0e1445482ff12e209bc0ed8d9b0472098c16e8df6839700dc6e841478c06090a08dc385013a3cc427240f5837600d2043c0df006900de41b85f5028e03d4617811b010e00dc0e5857a806f021c08d814701ea1d7445285f5106600dc1ca4087828e17d4797811b028e03d43ae8833010e1f1c5018210823703d40a385f51ab6091207ac8331f2a051c08d85f5106a3e64442876916f2051c08d83891f320e1407a833b21ca078c67e83d1043a17d44428735114a0fd46ad883517422b9c371804306da09344948c3b0e4238746c040f58bea356c0a388a5000620c441a90dd07ca0ebc42980f5037a112c2d086a887a3051c08d8da70713) (q (ReplayFast.packedGroup 6 0xd0419e838104190fae7a98e9a87c701140ff88d2875b17846c7429385260eb2164c2ff05910d6e2cd875f103909a63c18287050209a44e5850b0a2a0d6a1efc4110b950f463ca808687830bfc1c0845687371e6401c416798f2059a1acc3390b9903c60e285f7075e437480440db8bf608e407881b901b5097637f8257864a21820dbc2ff1edd058e0b183ce82cb1bac0e0412380062ed207dc38d018e048a01ec74f195a1e340db8427212217e407d87fd0f52325c01e8de1205e05941ff883906b1059601e88410e9e32b407d8c9702ca1e843d587a9094642442fc8427036e1c4c3c68839115a095a01ec74f195a1e8425187070ef600f212bc39b0ffa3784817817506b209747d7841c807b03ec3a784a30e2612fc01e82570e65097622c825d08b50e6e0b7816b205d0d6631a86631cd22f7c42f8a0b18ae38ea0b2c1771dc640ba07dc74f195a1e843a78cad0f521d3c84885fb009a00f42fc8427036e128c3de8713195a0f0410088391ad21eac45680d90ba23b8c0ba816f067a120c1ac816510820b341cd8d1501f50d661ac911921ce116c1cd403d884e128c3a78cad007a1c1c2af8fb087831d3c84885fb009a128c3de871308f23b14501801f02cb1d3c84885f9084e128c656816507821ccc261853687831f7c7d8872b09ed0eb62e485cd093e378402f439580062d121c9c2cd07710e4625290c71bad08ce4e18a11143e3614359885f10c608cc29483a4871f0c24347438980e6250a1c3c75f094617cc2cd838509fa081402643858be6428c791437f871a38da1bec3730b32164c20b860886f70bfc827436982f21b82188c9cb0b261a644d842ef803a0ada175cda5076e0eec1408d2685cf1a1462b897310fe0b2c80d861b0316102a16ac68519323412161c6e311890a8e07b83b684ff28744cb8a1f135219042dc81570c3508663e6821919dd077e4b480df2329072e37184ad1a89071e480845882b71ed467b414f9b7e218a07ac0b9018203d209bce87026e053c43387a917f21ebc06c86950ba212a400f807d1a5d053e09b83e92196295c8688c71199221cc0a78be082a314ac5ae414f978218d40a78bd8828b0fa48658a571d0e4344638815b028a452c6d8828121b20f7c21f8a9f19a5051674387a917f21ebc72c80d900fa10fc76b90e51f8504de86590d1026e295c6388151028a0f640ad8bc117b22e145e98bb50f8a1a1443d8eb9144218d44f890cf2295056e330815b2181051663890d11d0e295c8658137038e05440a2804f10b629745e08bd9170a2f4c5da86850b061f1475c887b0c6a18f431c8a2113e2349414c87f90f1a0294171887313ca0fac224879f0dde1dc47fe9162828b0544868813714ae31c433081451ef6430443981530f1a29745e08bd9170a2cac5e98bcb16ba1f143718d2513de27ac6c48d3918ae04fc6c6855310fa121c12f41459d0e21a46a08c6318e205120e3cc7102e304448688ba6828b14440a24151a19643445f04137a1a231c439a8137136d053e5c28bb51dd22f4a088ce87219643442f3814f02e205446d886730cc221a40e3811122c5071e14083070e92071c28a883f07c505c674385e7029e432c52b90d10396452c1ec8db10ce6198413f828102e2032c15b83b5088610fc09341718bce125425e82d51d7e32bc0b88b8f09e9072e2f382c321a22d720a8ce87029e432c52b90d122960444015857282230e3474390d1022221cc2e485cd089a318c24c84a50a66032c3c48c0b03be099c41f877082230e3415190cb14ae3a1c86886751b6219cc13f886905f205442e380cb05aa072c4e586a520fa0b643fd85670222177a0e5c0f30856069c2ef883f03950b562628dca82a30be41c68ebf0a4e054450c849d08e2210c3c48c0b107e1dc45ff826685870e741518a5705860e34025823917f20b54173412981960adc09442e7a182091c63142d58ce609fc65782d51d7e04a424a82b685ab032c25e85c28587432c52b802a8473035411c42a38cc20bac6db90c10a22318a09bd0cb14ae43443d48aaf0e1e129424e8c63026e071c7bd82a31b6109fe3398db10cc209fc4584239871a13ca114c23917fe1f643c2419d832a067409540f180960df411489cb045a0b5402f849f09fa14ec2e440db81e2036a114c04b06fa0b0c02f8561092a0b5411490230ef90b5613582a904d90b0e24f858b09f909260f7830906d20cac4ff8c8d0f360922141d15d0b2616641bf89ca84f71f2c0c9425b808a09ea122d09f10f908de3e8887c8423101c63b41cb88e6072a0edc0390559072e2628aa083931b4436981c883630db460e419798c645320bdc08100fe132400f823882e335f4352416780f217320a7c86723562fe20a3c583119234920a0cbc10d061a146958bb4817b129405e4125824a453a090c07d070212942c2411b81b234b402f40eb8ebe3caa06bc5410e1a453a05ec7b50e2d02560fc81b081230f741ba407582ce08da01bc6210c3a0bec31e804080232c3c6a78b44801308043f640039f3220c40018075106a00447348f1110662e7c5ce8ba3099e2ea401b8095141a265c0048491181a02442298ecf0c323ae43c684ff16f20f043c18aa10c0a1d8c025856501d50246418800300ea3c4441a8ba900222e7c7348833174600dc07f800909221f1443d8a23138e28844f88a1f12aa) (ReplayFast.packedGroup 6 0x19f42b946959c8e1252349ca0d013e21842b983bf08221152348c87d0d1f1f1433c407f992e12541b383951e8a0dac26581c5000600bc03f84910bda122433a8f3f0a4d19fe09e85a08cfb3b8433cc07b097919d607986678be21dca2c7c04b0ece4082017cd9d005d11ce17c82b3209d00be3d08395000612541b38f13005e3d141b584cb0b1e13ac3b384731ba61ea4355878d148613bc8028a0b18ae325c0df866710fe34141ff857307ae1162333c68309221a142f885091c5205e42af458f872a3d141b587a1071600bc3558f130f1a12541b38c970f52290c277858f0d061a14284847902de157a2c7c58302a6151c2c787cd0cce217c5058a1518ae271c705866b81121ada333c6350c7614243198123084a38822c7c9e71ab221ec2848635143a027c31985728ab7012c3b3858f0c0238a47308dfc805f325c78687a107161e3402c855b05c6124424a8f0d005e290c1ca8f4506d6132c0e283091e26151c2f68699107e12f43e28667080e102432f865d1ba6169483d863f14222bec4d486eb0dd23064145466790fa3664510863513e21b642ba87f68ab70e547a2836b0996000c24a855b114619961f6837e8ab70d9c24a839500b63d141b584cb038a3c4c331805902a60c243d0838b19661e34001823b1486156c39a87671f1613ac25e87c510fa287c50e8a2112aa34e450689f119e21fd43f9857f08c6088c39283530962038c24885ed0d32177a2adc367092a0e5402d8f4506d6132c0e28f130cc6000c24880830bda1a6441f81c5003212f4275873d0f8a21f42ad8d988cc70ffc2008455218e15ca330c05f0286168232fc6270bb519766c780d50a6119661ea83d71b1d0af6344868710f21fe414c82bd0712085a32bc4390abd131e04182df0e6620fc2634655844a12520cec0f3037206640ce857b03510bbe80782ee87ef17c40968de502460fdc82284f48c8314243c142dd87521db417f82dd00321f6c01d45918eda0bfc04185910cd6006231ec8a31b5e1b8231cc5bf08ee367427a8edb1e2518ce0a1812281f7012c24b80fb007d18c639f8f588c5f1444619435d8bc60dba13cc0791ab60d7413c8d8e8c5b07044ce462b81c21682314c05d00b2172a313c5170a32017a164c8ab059118961ef8458849f010c1b6824e8b8322ac719882707be1702310c1490aee1682308c5930ade1b72307c8951395183605a84ca8c17166c6bb46078ec222ac17f81bd1956342a302d0dd0b3226c2301c36b0995003e62d876105fe003c38745ff8c323e4c35a446f8e221c3c5018ad50a7e21a455885c281f706fc07d42f58bf21682117c7510fba08bc17a8733104211bc387449d893a1c3a2fdc7511c4515ae2cb85fa87df178c2518a330e862a341f7856b00ba173a2fec685046513961b98e59024a12942e48c5b108613922fdc58500bd17e62bd84f9139517d6437886d0b0a318a1c3c55f1436048a1c2c2fb008103b64c0898503fe087c06640eb81d603b44998c5a81d70e1c1c287b701d517be2f9836e8bbb18fc2d28ff2824f0e3422f8177024d176e2b782ed8a12157a0ebc82b03ad085e10b82ec80171cec0054001861a0002051c82d014509a680882688bab016469f45cf8c2219f22e5c6110cfd170e30886788a37184428d41238c62048a2d0c62d024503860708122815f02bc091459f8cbe048a2cec6630245165e33381228b17189c091413d827a048a0a1c143024505260a481228b0f1984091450d8a1a048a2c2c665024515ee34f81228aef1a5c091456f8d26048a2b6c6910245146632e81228a2f196409145118cae048a284c517024513e634e8122899b142409144498a32048a21cc511024509263f4818c80df18fc03741cb8e76072a0f5c0630491002e00581ea8003000427c4219880e0862115c449045509067bf824084ff169413f40c591560312181c05b0871065e3b089b281eb01740cb4025804a03d201fc767007d00ee3ad803a84731cfc18140298052133204dc5fb0471009e013809a8acf3b8c52a40ed8bf603b22b2c7671f5104561c0811485e31044178429d8ce6091a019c29d0065137e3d68ab688df11bc26f455f8c56048a2a5c62f0245060e0c1808888f318cc09142a587163c3425e8ec309d508f62548f13097a1f146598dd30a5e08f42d382a51282260425b854b1b2900c615b8478802334140188a1c8007000c008408f8006023a0a0c00302810546001815084b3000c12c428b80060a2a297c0030a5d09ce001827288d7000c235454d800632ea2a0c003136d14ee0018bba8a6f000c4c944af800612ba29ac0030ef114ce00191748a57000c8c444f7800638fa279c00322c513c6001914a8733000c1cc44ef800622b2275c00317091396001860c89b7000c30544cf8006183a265c00315e1130e0018844897f000c3bb44bd80062f4a256c0030ee112a60018bca893f000c3ba418d80062f92051c6190c3e063405144998b9a17442f18f60892b000c5b9449180062e9a134c2690f0911e6063848288e717ec84841c7838e1172238c68709d500de01b86390c39119e3438a2688a7010c6394451a1e62872226c543157910be3c18be90a1e2a3402f442b9c2e017a149cdb10525109e7758034883f00e47f1441d90e61bb41da441b8e421c9437484b6881b1e0c7ab882087eb160452043f387a6))))) (q (q (q (ReplayFast.packedGroup 6 0x73c341838b09d6160c659823b04f61cf425e8e6f04de15ca13dcaa90f2a1e5c01c83cd1c22401c5098a0b13e2315c15e426f9e5a07d43ef83df139606e40798149035107d679690110f061424224843907be272c86382a2839f1a24342868307161f0c43c81ad0f061e14284843904e2073c0ee857304d20f7c6ef41cf996618d4327864d0b4200e409782690f2e46442b94155871613ac7868583148632cc0aa815d0c6a1924326863b1ba6073c01c83cb19e21e5c5058a9d18ae100443d85730f861f1425e8f2d04d20bd20e7c38b09d63c342c18a4302c228745108a23013e27c44e38573056203543e187c5035a12f40bf8f2d0c82272a06ac5e71d4e1fe425482e31e3a3b3447284a501aa032c02f90c71fb106b63e6827a82c30844705827b10f505760aa86b7193627044df87cd0f96283462b8cf110be382c1e841559c22193c5314007892213bc7868a43061203fc11d81ab04de014c1e68e11035a05840aa815d1422284c50589a9129225544f88c5712be25cc1988db90ae6001c2a6887f0f860ffc22c8783218e13fc30e8438800f0e2c62b8211092213ac2c1868700e6250c10b80071a461cf4019c83f0979001e62b82110d0e047449088f901561a140f1878f006612a40fa891b000e073c78a80e90b7e0d4c23b8aab057909be7868a43071632cc07f826f0d5e1a2434380890f9a101c6cc87950f2e1572137cf0d14860e2c07f82ef143e28745108a23131628344f88cf1138e0e2c2758f0d0b0632cc07f823b056209ba177c2111c1621ec3e58088856712746d480cb09d90ac61c584eb1e1a160c39a85410d6618d43248dd30bce12742e68da9019509be6a1857d00720104324855d11a625044bd806d008a0ba4709878f1a4500ee01d80810b210976451904f10ea0be46d742578f060c1421c805e84a712746d4862a83ab052472b82688137156c03f402f90f6188c359401b9b3a006c786825d092a000c107809b04ae290c0178f4509521e340ea826f1ba5075624a8003041e026c12b801b1e2607547868a431e8a0d9c01782ff04a61e341ca87a51c3a06fc06a866305622a7443f83bf078a28742b990f30b3a031a158c6830d0a16742af8a670ba5075600d8f0d04ba1254001820f0136095c521802f1e8a12a43c6826f03aa374a137c649200a28446c489a90b6e16fc41483290e05006e1078367092a000c01784a901360e547a2830904ba22ac239826f1ba6006c2f6849080370bfc7b78ee3115611cc27181c504a613ac3c68069210a1b8402f90c7034e164c40881271b3a10cc6498267216a007c00d84c70ada12f42d286e30e72249a137c1c50bee0ebc887425d86ce000c107802f0136125417f825308ee14dc12e88ab038a3dbc2fb8473075e3b8c55f805e84bb36741b384950006083c017809b072a0bfc12985371e1a11dc12b8a430f1a3c4c24885e704ba387402d81bf01aa198c2e9887f08a2167212ec02f06ce000c107809b092a0bfc12985370922097440788150ffe3c4c78684770d061a1441f826f1ff638742ce855e84df179c2ef8a8d089a3afc02f811309b1097612e849106ce1254001820f005e026c17f82530a6e3b8c23b85e70ba6035470e425d892a000c107809b05fe0dfc70e425785fe32a4450866484a7012c3b68ffd056209ba107c3950c063d120b6c9cf02d905f650f8a1d1b1205b650682570e09026e2488d9d1e2600bc04d854109d60e2c07f84a90f1a000c11d849502fa20a4107816d1e1a160c0888dd30a6e169c3a386fd0f8a1f2c4ea898f1af2137425c804512fe23420b6c1c50bda05b2107c4911b3a00bc129417d892236740178253013613ac1c5849500060e540178d9d1e26124412e8f0d0b06150407f878d047605f4107898913da28746928e0b0f96037c08888d10a6e41c2107c495092200bc04d854109d63d14254878d0222374c29b820e84bb07142f6825302db1ec40b64253907e14ca107c9cf134e2b9451e417d8f1a1f341088a2113e234943fa8f0d05c6228c6a0904e81373674001802f092a0d9c04d822502fa14ca04dc49500060e5401784a91e2606941c58f4506ce2fe46a0809b1ba6094c2cb820e84a73c34184822b8b4a1a144c18678841f026c0df804b018e12442f8866707ee3d7c2ec85a0834b01ec2994199939e283412e417d907e012c0e2860119e63f540cc81a502fa3b8c3fd8d7082fb1d6c36d86d9045616543fd87c0818f050c6d2817d018e1124091416d9b5e228c31e83030a7a017a03fc5f10096199c33a812d13960bbc0bb8252805f1e841ca8f4506d6132c24a802f037e325a017c7a91b3a01fc2778a431e8a00bc3c6849506ce05b450e8a0d013e21842b983bf0c4905b63d48d9d00fe13bc7868a4307163c4c1ca8f45061200bc001849506ce382c0b682f31396083c2b3845905661004723857285673c3443f86830d0a19fc64b420f8f1a0ffc1ef887f10fa32142b986850f9a02ac0c983c5203246441078c97121a24dc5088f4302a62524779833082db3c3422f845d1dc60acc1ff83df10fe0fec341868502da168203fc7a9148636741c58f13072a3d141b584cb005e1e34001849506ce071403f89cb05e61a4c50e867d08aa0ffc348467d86ce12543c68f450f523674521839506d6132c0e2802f00fe272c00182f30d2628741c58f130d2a) (ReplayFast.packedGroup 6 0x18d40a38f0d036621ec64d8a1f0aea36244d48d390b6a18e20d9c01b092a21dc29781b31c7a272a10fce3d023d06ce2cb805f0106047a0bcc22b1e1905b624a816118c6000c107800706ce159402f81bf1ef605e421b8e2882c305b424a8161041e000c003801b06ce124402d829d0346113c439408597fe02120d1c5f10096411c333416d892a05844498f130006083c00d8007028e3c341c583951e8a0c2433985850a7e374c2d2868500f612f44c18dc90951058603d81610ce6374c2c285a50a7e016c0b68d9d092a000c107801b000e051c7868f130d0a3724297416d892a0f6470d41619d0612520a3c8a304ba19bc556859518c5001e03d8006823f0a0418383df0b161a8203ac6850b4a18dc6a189c3138226fc4d4899718ae16dc30c887b02c2121423d85551cd9001e6ce8f13000e13ac1c5801b092a12f403a88a31e1a047c2b9816d1ba6051c27841998a120f7a0a3c5830f8a1cf442d8f451966083c07f8395000608ec31a817d01a2270c50f8d43057a21f2068c7c50e7a160c0be82991d86051c4d4898b1a7205a460c896f0182034461f847f07c613720bec5830f8a1cf44f789f5135234e40b489c7183203046a186bb0d1205f20a3c5830f8a1cf4692814713de27d434489a91a7205a44e38c1901821aec0bec0d5122606ca0b6c137092905a669c89a90f8a1cf460c85b910523ae434480a6823f13ac2c184bd0f8a1cf442d83951e8a0c246598003047612542008ee11ac6287c50e8a21135234e44b089f1026e25bc761829902d2374c1d583a302b20c9c0688647187e16fa068c46301a2108a03ac4bd1b3a3c4c00384eb072a006c24a811f077e318c1ec857300ea19bc43641698ff20a6415c8c4b05d101d628e838b0f8a1cf46598f0d0b063b8450f8a1d144234e44b089f11b720a6403a85f4823f006c437800681ab25bc05386e90381029e4b787210e3e088c08f40758e7a04cc098813500720104289896f03821ba4259871e80cf0bec03381c0800f36741c58f130d1e001c7898a4309d60e2c00d820f072a000c24a836701aa18d403a873d0a8212f40538dd30c7e05a40b6887c82d3000c107801b14863d1424a8367143a027c0b4416d948618fc200816982aa15ca053c5f70b9a17ec180407581aa18d41078495000e07147898a4309d60e2c1ca8f450036000c1b38075014e0f2c67887971416370462b857510f62fcc34185730db217dc6e9863f02a9029e5218f451e26029c50e809f0ae6083c24a801b0006094c31f8dd3039e0cb2053c635041e12540e28a431966006c1ca800306ce084443d887d17e61a0c1ff857302da029c2ba81db0db200e42fb86531ba5029e1ff816d196603fc11d8169014d05b60e2851d0ca2431c6e987fb065905a63228154814f118c15580390ff2234c12d407581aa083c24a8007038a1aac7898a4309d60e2c1ca8f45061232cc00d8003047612a4299878f02d237043f98327064a0f2c1e689ef13da27ac4f88d8902da066462b8a3d1e36121c41486e710f621f403a80410c2a0d2405381c082d3290c3c7863509d632cc2ba85790afe05a40d183cd078a00e42b981db02fa14dc2fb8f2d0db2122424841db842221ec156887c834721846e18a0b18ae084443e821708120e220b4ca430f1e0f2c67881f114161d4c62b853710f617dc71540d5800e3c4c52184eb07160e547a283091966083c001823b01aa15e42bf8169095212bc3c7885f1b3228445098407081236244a489f100e6037c3fa894305d2014c14683cb052a068c19884770a6e02c42fb84d282d30e2c10f838b1e2609bc2bf857914860e547a28309196605a443d854d143e28741e583cd1a72265c33c804100ae25bc6cb899505f6215a0b4c38b1e2609bc2bf85790aea0e547a28a431cde15cc1078495038a32cc00d80030d061a3424885ed0db2073c8518dd30cf209ec0b489db13be28345108cf10e3a08440ed887c84f70d1c1118d99200e064c3cb83cd007105a62d286830afe0c2439284b102d2177c4d289a901c6315c5fd8a1106a60844678871d055509be1ca8f45148639bc2b98253841e125400d800306ce055206ac3951e8a290c789820f092a001c275838b0036000c1b380d5043f1cf433c40d59cde15cc0e28cb301fe08ec554878f0952055410f80d5143a288450689f11aae218a06ac21110f61a3434580d4843f2aa473785730f2e1e541848cb307fe0f7c43e90070a8e287c50e8a21079a255469c899713e200e402080570ff223dc4ca8463057601b41a98e3d0512094c3c187df097a087c6cb82fb0382140c050861e84a7145404b80e8839f0be41ea8e0482ab07140a783df02aa0f543fd4155838a189c0aa8439218e031c02f415585b2272c2bb855e829f14242ea865e81ab2aa43cb879500e6064c4a1803905d20f340a787f8800f3c4c52184eb07160e547a2801b041e125400183671e1a160c248800702aa1a0c34286890d0e073c1378193042228745108a23013e27c44e385730d760e2c27585830c6a19246e980d50e6a094c2a0426f892a006c7a28a431e263c340018395041e12441b3800702aa1a140e78683071613ac2c18cb304de18d432786490c9a00e46e983cb19e21e5c5058dc118ae1cd42a08bf304a615ca137c49500363d145218f131e1a000c1ca820f09220d9c00381550d0a)) (q (ReplayFast.packedGroup 6 0x21cc23b802d0f1a36342b989cd18ae3b82069c383037e034c09642f5892a0e342fa887307da113c0d142bb85761252179c7a9092a0ac42b58585023d0bbe2c38495018a3dec63184a50872277210ac7a90e9e085465c8aaf0fbe128424b8a030a361e22106c0bf1aca27e41df820c85db15ac10486d4823f047c28485d4841b3dec0f18635154a292a062c7a9092a2bbc062813681934394064820d00ba1e242e1844885d312541f480d90b0e430215cc5f905710b862d28637047d0b5e24a83d91bae0b5a16ec49507b2099c15885970b0a017c14090d9077610fc75242d7892a2fd486c80dd07e50aee41f813685730bb42d0814913950ace2af85a11ff603e210fc2b1092a165c2c28bf900be0a0410f42b1892a0f6443990c10c6614243bf83df1d110ab624a829d00f90aae24a83e9202d07fe0ff88f7032603a41c7429384420b820b2cd9702ca2682117c28f045e3d4a137c68304dd0a26323852484f7032419f426f8b0a195a133cfa50b2e16146238e1a84bb273c4d389a106be1c0a129c5950942094a12dc68b0aa21862129c4390a8909264e789a713420d7c61b42458286017a115c5771395083e05785a083bb0a24151417b86160bec1fc8939078601020bbc87f07fe10720b8c43903aa048a0b3cf85077500b67c2816702ee0f84016829282cf43046d280590525051e0b3805e826b143403c40cf838a17dc1d740c59aea17ec2528db122a102de1ca857304b24162053c3d306820cf41c090e5077501fe2c98e4d185a0a2406783d70ad22ac436e403b80be2b4419e84db06d1007628b862721ba0bf43d381d108bd006e13282670eda013a00bc63f181d001e1348bf4800712446ce803b0006125400382ff072a006c10783671e260944521883f097a01fc0e281b71156138c2f683bf003a12a405b915d0b32164c86380170ada1b6c31385190685005e27587390dc63d142b9809f13b6154c4a983ff061232cc07f80c5026a258c4b289671b1224744bb8a171a3e16946e9801700da1f4405340178b5603fc0a3801702fe1a344e582d70f0e13fc533861d0c6a3b3200bc017023a41a447c80e8828f04cc0988617032621943cd8038826b3d142b9809f13b6154c4a98cb30a563f7c0998271014e1e1c3e8851b023a118447c801701d241a2062c5ad026a45e205bc5ed09c606dc17f8e570fae0d8434d84130a4e177c4d89133115e05ec4038266803b17b427188ab038a20fc17f876103e605c463780c51cae0d8424485270bbe049c00e84c880ff0d9c24a8003041e006c003803b107e12f41288a431e2613ac17f8f4519660e54786814700fe1cd43b084a90dc6119c0dc8053016e054c0ee8e0b032600e41a5879b03e2362a0eec01b034a12540038251148600ec7a2820f143e28744d4809f0ae6404415b80e1090602c40658dd30a6e31d20d2c4490f05054e20387d10446091205bce111416315c05b8407046d02de7088a0b18ae382c18486e3142224744a48d890c9e0f340a98467032602ac0d28f1b066230dc05b85ae834b24dc7a182570ae610040ee40538dc6119c5218309196618ec3428447034a014c1e6871d0a9a284450587d1123a315c2d685ab1c160a2c0c9801703d2238449b8276834b1a1437181b908ce06945088a1f10aa382c1658086834b1b8c0dc8d89034a1e6c0f886fe834b0c24371891d088e029402081a5127a0bec3e8827703d2088447441b9a1da231c68f41a58d0a279c43d81a5143d01fe17f807f1041069669c86e30e721e6448e896f070905c63b082b2828f09447868a430f86395c3eb806f037203cc2b983df08aa0efc0a381a9029218ec342854c828f3c3452186830af618ec2a6407f84a2290c17f8f451eae01fc02d858d028e15cc03787c31c95051e17f83df1c96395c405846c80ff3d5c5c1880b0f0500ee0018495000e006c107803b05ba100c1d4406f813e41aa003ca3b028e290c1078003000e012c00d849506ce01bc341807f0c6a05c43b38cad1ba6192431f8f0d02aa07143008cf31ebe16820b8c14710ee069203fc14710ee06940378147000e006c1078395000612543b38cad1ba601ec3b38cad0aca1bbc521838b10ee012c2688f4519660d9c25e87c51cde15cc0b8887d07fe01fc78684ef09221a142f88179037e00fc02f8561036710e4550417988b20f5c0d1407f8ece32b42b2804b038a1804218805f0ab601fc24841718612287c50e8d39141a33c47fb801310c600d4020832712fe25ec0b0846910520a84110872680df051c521838b10ee001c26883951e8a0c24659801b041e000c24a8367092220fc2f88533097a1bbc1b787c51ba621ec50f8a1d135234e4506809f19e23fdc00980350082241c49a897f132225ec0378f0d0c921534193832502c220a42d382a1044223ac393827700e212da0b0c9a9123a2d6c2de406f8ae6265c0aa85a50c7e365c03785b8828f006c24a816118c6051c439416d8b4a260a0a3c495041e05c46ce8f131ba605b4254849502c2318c001820f0036001c0a38f0d00960e2c1ca8f45061232cc1b381790b2e017c17c8491107e068c25e808503561f1437181b30d121a1c43784431d1215cc5f98a1f1a72247419a8c9c8367000c0b0859700be006c24a8367041e001c02582f902da124441f808501ea078c25484bd07161f1412485f1033a) (q (ReplayFast.packedGroup 6 0x5e39c86e31ba620b412489db0aa626241848395061615cc3f4801713fa30e46308f590f1a078c24a840f09c6029a00bc00d061e0c3441687390dc6374c5218cb30d560304191832113d228943288a11069603b2005cd9d0016000e08b80028017008c03d84a91ba6002c25e873b1eb21b8c6e98491002e169424a856d11561cdc84987a70c4d005e0068dd31486125445587370f1a005c57d856d0c6a424a011c00d00f612f42548dd300161cec7ac87350b361b8c7a28a4300461e6c1e581f1069628446c489490e060ccc23b80bf099618046ed40239e8a01ec25e84a91ba6002c39d800d1966290c2548dd300460156186882d00aa3fdc32980c1027e0512011c4a9097a1b8c6e98495001a0c34187802906120e541858573105a3d6426888ab0e6e0bfc20783770f1a0d5c49f845d04ba132c28e81ab11fa02fc011810e80173c4c25e84a90922041c00541518b520a8401480350b7e274c855400b801a3d145218151001a290c7a2802d001612520b3c651100500b61e686530182147a005c00d115617a42cd84d10dc6290c659802d0b4a16a42d3856d2126426436f8635099606ac40180bf0072010446989810382095447e89db021e002c024402d801a13443718a431966268448d88fd12a6276c50e89cd128a175c09b90ab0072234c0c9818703220e5401684cb017e351c08781ef009104fe1e68653027e16e2083c00d1e8a12a4521810702a31e6c0a4c3cb03e21412083c4a9097a1b8c7a28491020e12520a2cca3072d041e0068309072a0c3c186882d148600b426580bf020e00a47fb86531a25041e08385ba82830f3432980c1117504fe4d789a9129e284419986fb10c904de3e882c6820f30144d5878d183e1cdc38081ef1eb103b602b8035133e06ec2c4847d09661352068c1431c3a0752064c5e90b36424c37083150911029e45582ff06ee034400d8e57045a0ff48ae408d87ae0232050c1490c422a3c313400d892a0894006408f87be272c0de8458805b0de425a400d805a00346ce83f11e1a3c4c04784910d0a09bc0a082e90b0e468c2248498811f00b40068d9d092a31c40a2811707e204da006c495005a0fa40478f7b05da125401683e9011e3dec31a8d9d04a20e2c7898dd31e1a00347ac8117072a32cc2d2868500ea13ac05382750ae61cd43a786ad1a0a12f43748a1f143a08743e289551a72265c83487250c3602840c4825b01da106a053cdd3022e0e54786802d011e3674789849504a20e2c03a84eb0d0a16941f48f7b0c6a1ea411f86d5134a26fc49481e3001a3d6424a85b70b721ad423b80b1197209cc66984bd06ce0e0c10e84cb020e0932047c00d1eb2045c1ca8495095209441c5808f1b3a3c4c05382590ae6032433c87c5058504de006807b02a1032624a82511b3a3c4c006808f07163d641ca8829092220fc25e87c51e0e3b82053c02d001a1254053826705620b74433856b0b2e0e0c3f681fd0192334a053c02d092a0fa46ce8f131ba63c3431b85a505c2269461384951b3a3c4c3428dd30c6e029c669812f0706019416b899707fe204a016cd9d092a0944016412d937626d208bc843092100b60168490801b003424841119086000a084c309017e269c6468d65065e3cdc14d86f90542332c01a400d801a094424a40d1837a106422e40c5817e0c244ba882f0a92232c481894f0c8e192c2dd89f903e20abc01180e5021902361ef845a801b034415580d1092a003441f82ad026d0036254849501a20fa46ce86551e1a3c4c1c0838b0476374c41f84bd031a023426880c5043e210c7898573095212f437187c51ba632cc1ca825917e6054c50f8a1d1442288c6c48d39123a3bdc4f889c713f632744b785a7001a045c11e40c58f8a1a14062863710f6305c6ff408d895212f4371838b092a0fa46ce8f130f8a06341c084eb095a1d1c3c688730212346c04685a50ad5042624a83e910e60e041ca80750ad60be410181f681eb042481540d18caa20ec016c84301a21ea40168f591e263c347a2838b1966000c1ca830901ea374c27982f309e21a1403a85a50c6e11bc2758735042a12f43e2821d10f623146778a1f143a1ba420489551a72265c805872500ca155c12d80a101d903d601684f31e263c3406882ef0d0a125408887a907160f6427881770c6a36c45118281138e059c6a1800509d503464218f45005a3d6425481ef011e3c4c1c58003072a0c240688dd3107e12f410e86e3193a05344ed40d1872a12a47ac8f4507160aec2f1883f097a1f140e5402d908600b46e9823b1e263c347a2838b092a000c1ca883f097a1f1407a86ef0f5204b417985731dc2287c51089a9129227c475b813f01fe05b4275873d01a105b624a82f50aca15aa068c38b0f8a32cc42d858301a2349414c8647084504fe6e9820d099504b6342807510f613ac50f876713521c3c6d48b95092e132c15b80fa81eb0e2c78984bd0f8a0c247868cb30952063437180c5043e15cc2008ee119de287c51082211b12252448e89f1027e3adc1508426818b1a140b6402d9e263c347a2838b1966125474380c5022212a44218003072a0c2441f84bd026e06343e286e30bc600b42c388671b621a14146887b1306287c50e8a210b5634e44b08d5313e225bc0f18eeb01ea05ec1408572805b125414e8c630bc612a41c58a330b9a) (ReplayFast.packedGroup 6 0x210c37183950612054c038885f15f6284450585ad0b5636244aa8d3918ae1bfc0c885d7001501c62b98053196618d43218645019e0294265403380a632cc0388032819f22ac067865b218e0212038c6e30616027c1e2901913b628742828a111416175c09b81f103d2362448e895f00e234840b24001907e000c033805309521e3c1c580a90f321e6c3c68f45196616c425e86e301ce05ec42183950612054c0878a11141625244aa8d39123a315c2eb85ad0b56064406f828b006a07a47948000821f210c1ca88ab018a0e7425e84a900a632cc38e8863077e021405284cb021e196c33d849f05fa1702052c03502a60c24371818d014a254c4ed818a82f73d140298cb30ae613dc18586b91422282c0f4891d12be05962d5817a81cf12a425e86e300a61e3c1c587990f3632cc42e8645028200d40b2857310860e54184815303d63d6408784cb031a02943098953143a32dc0738192831b20bc48c89a112b6277c0c5ca1d01ce175c06f41658dc6027c4ed8a1d0bae04dc12f81930d1a21fa054c83f01b501c61858afb05f6078453b40679b3a006624a8491003200de41f80b28033000c254803700661cd47898f0d0e321ce439d84eb1eb2006426586e31e8a014c659807101520e740ab8ddd13ce43cc50887cf0fa21c6c4a98a1d1292210c1ca830903220d4408e819301ca019c49b81e911d20cac148827681533d140298573002e027c4a9806f0e3640aa008c0530022005a038c7390fd2014c65986f7031615cc0ab80711422282c4a48c571e5202a2038c68500a618ec659818b0f321e6c37187e91c2205040b280a9143a288c4e3818d00e2210c1ca8309014a24720c6ccb30fd2014c20f902681530504342863b0f321e6c80d82cb083e02a40c989bf0d7d05964e18a1f20360b2c0b2418b8f321e6c04f80bb143a050480d8e0904be08dc0c94037800612a401b8032801b00343144189801a173a0bbc00d0b9505b6006854c8167003429940a3801a13ba029c00d1485011e0068680806f003478986e30fd23c347a28a430b6202cc1ce81570d0a028c8798ddd13ce270450e8a110f9e1f4443f8d89008e1bfc37e81e900a600345218ddd141625cc65985210902360c01b85ad03160a2a051c00d1e1a3c4c342839d0dc61fa45218799014628445058a151a72315c4e385d7026e21fc029c16d0816014c0068a4303be409a0b6ce0b002d02a63428c5710fe25cc3cc879b0c76015c0a089950326382c0c5816d05cd028e0068a430f321e6c786863b073a3c4c3f48cb31c22218c0a080a300a6005a051c0a9121a010434286e3014627044ed8a1d0bae04dc0b2c87f083e39540c940a392f61b8c4e780a31b2e2684246856305f5028e4cb8c8d139e028c190831f08ca3f420abc16501a20f7c27c8128816700343718f45148632cc2b9830b013e0f144ed8a1d0bae04dc704811d00e6064c479893d016605dc430853b0a0a28445058f43123a257c78c8157076505de1e2830b0f360504708864f1416147c3dc895f02ae0d92059c00d14863d142b983c5196602ec0a088610a76141450880b303e2362412041418f360e6a05dc3c50616193c05d851e820f1cdc86a8106821322ac0a040db9156042200cc5e305fe012c1c683a901b60b1400c40a586121b8c02080a505f624f40f4829282db16ac31d85030c3905960688ddf0b3e1e940b841518d0611e20a6c0d1076e0dd41ef85f90253142423c40198032089c09441458bf211e20a0d15d050616646f6413f8bc2387433681c307ae0214842410f91560dec06790c682131784288856d0cb63e8442182b2820f17cc4eb916f1cad03b624f80559156395c40e881f0b260152074c8ab01d1031606490a30cd21e9c17e80c503a2342c72b40e981924354062c59b0d4e0322053c2a3139502164559193091101de0e1808c80ab0bdc4e54003801a000c03d8d9d0a65011e1e581f1148d00a62d28164801707a41454003800612546ce800d00163c346e9802909d6290c3248f45095232cc03d84bd0e7239242488843072a0c2468785a90b4e029c02340298016374c6ce800d00f612f42688a431e1a19247a284a919661fa478980291eb21db417f8117072a0154265804b07520e3400c8ebd010a089c6cd81e3216a1ae41da857280ab00345218309005a3c4c25486e31e1a192465980bf018a147c2d485a70796011c0848953138228740738077066a0d34203828b04c2317479b4047801a290c78686490612147c1e583c5005a3c4c25486e3196646ec0a98151006a07a479b8221126a07644a540298dc619247a881ef0e7646ec014802d029a010401c892b1382276c50e88d51282266c5158077049607940c981af008d00a6416830d061e01540148d90818343a454a80e3069e0e52011c309002f210c1ca400b895201ec25e8dd31e8a002c2758537002e3674001800d097a1ce43718a4319661aac3f48f13004616a42d380c101d207a40e080ed03e20544328804081db0f3432989ac81d33b6461b40c1801a1fa43558cb314863c4c01184910b4e16a439c85b310860e5452c80a7817e03043cd87990072009447b82550442254c805834d031e03a2011c7390dc6092468781411236249c6a6898913b619444e6879b0172154c61b81e901d9005e39c86e31ba6008c00b8a3a804720b418d831d18c1)))) (q (q (ReplayFast.packedGroup 6 0xd2022cf1300020e2c25e87c51e8a014c022857300de3d32022cf45004603fc029800107163c3425e801906ba13ac39e85830b6208ec78987c50dde32cc42183950152382c108901b10f621f406680df057a25f446889ef13da27d4022898b141a271c00780ee815312f41c584eb0e7a3c342c18cb300a6287c50e8a2112aa28344f880a91c2233c415283f508c5028610880a10061029e10880a6815338346f740a799e2020c00981ad0061029614c82170ff102863cb87f5052e218204dc2810c4d02262f081c5071a1fec32e408399e2004c7fb803880ff18842ed89ca80ef0e340e281550f5a325c31383d7018d01c61c681c50ece026c0d1400f8a3a1934863885f0f1a14a40e786b300be1a0c0a1800e80cf24ec20d404f82e62392018c03908c6076c3fc402f848a3992000c491022236740008490805725241978f44800320fc24a80010921000e440887a8003000c45584bd1e263d14029803100561aac00087e9005e13ac0418dd30c7e019c26580bf1d8e26944d589af187625cc497898d120a1e844de804f091205fc0de8607082601c436e8f59001a1d04021810d01c606a4097813b00ca3c5c02f868b09fe1c2c03b8fbd096211d407b404f92e616944558cb300a61e84008804f1cae1d842a3803700fe09a43c18f5907ae442427f8515054e0e5478b809703020c241d340678f4226f4188841300cd020e0008003006201842f087a11cae020c80885311b1e10bc6f040839cae0c1203bc4ab0086086c15f872480e3104c0de88ab0b3219dc863826908b239941cc40678d3606f445585ed01e626c436d81a90b3205bc0bb40618d3606f445585e1075e1b6c3388d0a809f395c45589cb07be0bdc03b8933021100be01e875f115600bc0278061009a12d402a90c7088a2dfa030c02f0bd203ac3af859b115613ec21884c102ee272c17b807680ab22ac84c81c5112a1222027c02f0bd203ac45582c905fe275c0bb81c3191e01da018c4950ae63d14018802b000600040308491037a22ac029809f12a60c2c25e8f130d36019c02785ed136203cc02a86db0b320bfc093817680cf1a6c0de88ab097a3c4c2f08843075e1b6c1ca866d1d5e065c7ac4061892200f60de88ab0b361a6c2f486de806315cc24a8001000600ac7a2803d00a6027c4a9830b097a3c4c0188491009e01543b0801080ab3d640288eaf124a0e52027cdd300a6242426540318922000c4558001005600c43368933214622ac72b80610b26469c4e5403d8ebe004424a40318bc2172478e806b094a146c4e587a105b100be2f4859b11563e0c36b81c3091224cc17b860a8057000c000802b005e00c424a402f800600ac0178494806300c420980a0806322ac3a58ce50062070c01e403191561d2c6728031007b24cc40e881f0b3217aa018c8ab0a320f5c308860e805f00043a5828f0f4231bc1f5402b892a00ac00180010f42053c1ef804f1cae188428b811f0c4d00ae789802b000615cc24a80010f423d1401788ab00a6027c50e8dc510fa1f0c0f987850f06280c8c78714805f22ac3af859b0f42004430581bd0aee0bf431386dc8057125400180db092100463d08054800712540018001006200446e9802b1e1a3c4c7a28cb300a60004001874b05fe1e8401740118002000c24a8011006100ae24a8001000600f40158030807b000c00080310002004601e82ff002100c61478a031de100ae3e987a103ea08bc77840118e961f4c01840038002000c041802b1e8a3c4c24a8dd31e1a014c324857319661bbc0088a1f143a288c4d48a0d1402271c8028863077e0f2c03840118ae61e8478680530c9212f480d8067072a0c24705802d0112004424840898b4a1a1443d82cb0f861e0c27f85ff0c3204b4044401181a200441eb90c704ae10e43ec8144802300440524067a0360d1403385a50d0a0b9c43f82cb137e102c0c386b48023004417b85f88107000c78984951ba63d14000808305fe3c34029864919661d843d08117072a0c2401780a7092100be3f4802f143e28744d48b95087900be342864910f600bc3e185dd1381029e3d080a5077e431c3dc817103c614fc38b40a581a200446d284f90bf208a41ef87d91be1020e78680530c923d1400087610ae61ae40f18cc480e31fa42b885290a5a1acc2db86830b4a0042033c7a1081e013c06887c31cca21ec21c8150809f03446b787850f06095c0d282870a120f5c053401181a2003e23c850905d5000e24a80011e8a000c0158f13092215cc25e8f0d1eb200047b484eb0e823d1465980530dde1fa40ab88430d0a18ec1ca8309001e287c50e8a23015a255469c8a0d132e43cc4e38c1d1c2221540d08409080e15c441485290aa619aa007c7a110f6013c43f4003892a3c4c0088003001e130a001c01106ba210c00140119e1a12442b987610f423d2c6d4849d094a00440cb86830d0a1674107404f9cfa0ffc3e1830504d2082c72983d7076d00c63d0840c80070bfc3b087a11e96000c6d4849d094a08a4863819701fa00c41db804f087e09b2007c7610f423d2c6d4849d094a065c07e8e6480071e8400740019b3a01ec24a8001097a019c00184a90e7213ac39d81071eb100060008494806f0c14215403381061f5c141400b881e0ed2000c4911e2600dc000800300ce3d14054883f095200cc0298149097a) (q (ReplayFast.packedGroup 6 0x5c76881631d8d00be0f386c90c5a317a016c0010ada22ac0e283830bda007436d402b8002080c0fc90a3028d009600082ff01e20e042f082630782330c2cc8669089a0d640de806b22ba3be400d40218b3e091a00cc63b0bf9005e18c8001892a12440888d9d00f600042484013a18e00bc140800a801f145c3d58252800300846e98001071612f4059800f1e8a00640098f590c6200942758029002e014c2d28f130f8a32cc184821d043200b44628cef0dd21bac204802b0d16064c145808301723fba015c0530c7e3c4c3e28cb310f605b40018a1f07961e5469c80350472037a012c001071612f400986311eb200640108dd301661bbc0078f4509a200a400b85a51e261f1465980530612087410c802d118a33bc37486eb0812009434580cd032626140158082804b014c31f85a51e261f14659887b02da000c50f83cb0f2a0094020897b02c100a6011802903321752014c023004f0f5470c401380320084000838b097a02cc0078f450026374c26580bf04763c4c3e28cb300a6012c01185a50c7e009c275873d0b7237644d289ab13521e5462b89f114223fdc0508016804f169405f823b1e261f143558cb300a613444218395061200b4014868b0d1a009c055811d0326245446a8083036a01245088a0b11fe0e9c072810a804f088c2038cee804715b431386570cc1004e11d80190042374c000838b097a02cc0078f4501fe210c0388023072a13ac03b873d00a600b478987c51966169431f80290d161a340188a1f143a25244aa8d39123a28346cb896f002641ec0ff802705a100c639e87c5042204740c98083142226a469c8c1901a900a6029863f0b4a00b478987c5196621ec0b68003143e28741e5879512922474020802705a200a2010c491000202cc25e800f1e26178400c865900423d64036800107161f147a2884300620e548518309009d01b6000838b097a00847ac800f0166178400c86591e261f147a28023108619741ca804f843a33bc1ff8e188043003c00c800101663c4c1c584bd0f8a3d144218395061200842f086590062428c025c7ad039d00c62f08ca51e3a3e146d283bb1bc20a046c7402190860e542f08659038a0e3432e808905f2081417883ff07be122443e8cef143e084c4aa82650182044c2ef827d098a032a00cc0011e260e2c25e87c51e8a014c2b9806f002d003e03d84910002003c2798f591e260e2c25e87c501463c347a280530042132c00c8dd30c9202fc00b8345061208741cc851f19de0efc1ff845908ae373c1c940198042000400784f31eb23c4c1c584bd0f8a028c00c8f4510860e541cc8309043a33bc1ff8031097e012c0e38dcf1ade0edc2e28ec4809729f414382d3077a373c22e40319e8a014c0008005094602c47c28a330c6a147c1df83b9059a115a010c001001e13cc1c584bd0c623d6478987c500321bbc0518f0d1e8a32cc02980ff0046210c1ca821d043233bc1ff84090042374c324802d00623ae40be8687150e0fd40434031843a1f140188a1f143a34e45068a6f1a8a33c400986e9004a01b2018c7c52036012c08e8083127600ae5088d3908350086000838b097a18c401084bf005637a4388870f14061294210402b8bce3b341c8804e80433d140118001071632cc029800509463d7405886350a3e0efc1e683cb023208d41668aa907721e341348715055239ea007c4910476003c6e980310996005c7a280bf1e1a014c3248f1300020e2c25e87c519660c24016802109a21cf475c816901521a244f78a11014d00860298f451e1a192400080bf0612147c1e5802d1e260e2c25e87c500321bbc659809d0f2a004c6ac8d9914221a243438407135234e401580cd04623064010898508d20cd4393409d80720104025897b143e26a40b085bf0b4e123a036c6490f8a00fc3ca8581155100fe3e2803500720104025897b143e34e40b0896f054100c67868053001e374c324823b1e2600041c584bd0f8a3d1465980ff004600b401884eb0b061cf475c8aa90d121e543cb855d00721aec4a089c5137e27c462b80a480630e347868053001e374c3248f1300020e2c25e87c5014600647a288430aca0e540378573006214743ca805f1b3206fc1ff81788063014c6598f4500020e2c7898f0d003212f40078dd30046210c1ca80310f8a01bc2b985650ece00b41c680ff0c92028c0368a0b18ae21f402583ff007205e41e581bf0f72017c01f81e31c4d01b601686490f8a33c40419005006a1fc40258a1f12aa01b42ae8c9b0d0e027406f406d8d1206140ae404b9c1601b2018c02d0c9208ec3e2804b13da28741fa821100621e5c1e58cdb052a1ee2025c4d1005a19243e286ef141a33c40418013006a01044bd804b00da287c69c896f054226840b086e9004901b6108901b0325012e0258767071a08ec0368e0b0812118c50f8a2119de25544f88213069e1fe413580e30aea07ec07d858e801f3c4c000838b097a0064786805306ba13ac00780458c763ba2007c4bd00020e2c00c835d09d61cf4786858304763c4c3e28f451966014c02284cb001e15cc05d809f13da2874152829907ea3854231400f80320d7402284cb00a600041c58f0d097a13ac39e858304763c4c3e28f451966210c1ca83090152382c108901b10f621f406f82bd13de27b44fa8949141a271c7038cf1001e) (ReplayFast.packedGroup 6 0x45c1ca82590a5e100468285ad0b56287c50e8955141a43cc8768ad7198e050401a895d037608847338353020e041416a4015802a01fc02480151e2615cc015839504b200747ac8491097a12a439d840111561b8c01684cb0362255c4ef8d450f86013c27585370295013e455859b01923f2c313401d8056012400a84911156034400e80690ada168432b80b922ae048c07d402b80920054085807d02d6029c455801d108602c401580ce8093005403f801501b6013c2614015802a0394248400b825a03dc207910902fa002a00acf0d097a12a43718f130fd215cc08b839504b201246e9805709a200547ac873b043a03e450f8a1d1a7224745068d450e46169c06387cf113d015e0298cb31ba6192420084a90dc613ac29b87391c92119c0dc8d0f062e054c3cd85a9079200e4020819311e6382c50f8a231352271c2df82db018500560298cb31e1a374c32484a90dc6134400a84cb026e033450f8a1d144626a44aa891d141a271c025900521da331c06380570dea0a844cf85bf044203d40f240cd80a6192420084a91c12406c43e87d10e36033406f899f018e284450a89a912aa271c8159069020604142df848b03c9031e02984a921da031a09bc0531966192425486e302a6059c07c8a1f143a288c69c891d141a271c06382db05423dd406f40f980a632cc25486e302ce054c2008e09203621fc06f80cd130a031c5088d39123a0cd42348c9e818f014c65984a90096331c01a4049822e09641ca85731e1a3c4c25e80491eb2021c2658491013604dc063408780a632cc254873b02a60874200836d036233bc4a989550f9e273c5068a1f03da43b456b8e09010d01260688048815318fc054885e804700a401180f90502067c39840e188721eac0d98fbd08f2141c070412b822a0edc1da814322b102f62f0814507590246075876102f602f449980d9025501fe03f80f9012100ce455816501ee0344019410d860a03b40b880d91c3903b6182800720220f7c0b880d9006d018609f8060818b03dc0a7841303b9018603080ed11560312005c0f7001643940a84033821a0bfc04781c31c3a00ca0b2c411050e05920becdcf021d034e346840910fd00060698000807700ec000417b999a00020bcc3ef0001046e08d8000800f001c0004173a23e00020b8c3f30001005e00b823282d70df400040f181e2000204ac09500010026004800082d3358400040d781ae0002092c12500010596740800082c73f240004161a02e00020aed02d0001055e202800082ab135c0004151a1a600020a7c5590001053626f8000829335a400041479d6600020a2cd5b0001005600a8000827b2d3c00041378762000209ac017079d04be2738000825b3a4c000412b93460002093d14f0001048e86e80008243446c000411f9b5a000208cc017074904561ee800082273964000411199f60002087c8ed00010436635800082170dcc00040d981b20002084cbf50001041e00b837081fb0d0400040fb867a0002061c017018503e61ed800081ef0f4c00040ef84120002075c207000103461c0800081370e0c000407f8c4e01fa048c0d1012201fe00080d100fd024604d83ba80ff048c03f84390121039e26180e580020f4c0a640a18002071426f8da30bda034c2918c971db9020e00080830249020600085ed040e071405087ab0e2a14e429f849b0db209ec24482851a39016e000805b010103560008767059d033e72b8e1d104500ae000807d014e22ac17b82fd0056189c02f846b0162112c4e584cd1d4a152a03ec00106fa22ac0e28f3d00561b7428b862721ba0bf40e6402b8ade08aa012c00121ba098c837842505be206a00dc00100d20bfc45585e11ab600ac012801b084a324c0de83af00f901a600085ed038a138c0db80cf034e10cc86e859914a601a2067c0010c0a06da065c19b0001031e000805100da179c7e9911b1ec606742cf8a6700be395c50240498002396403e8e1d009103063af8dd4817f2b44000407980021d0c38787151ac2428c2e885c900f2046c19b83390a1e072416040a98f1a02a2057c1a5027a441405740bb9ec6000205cc0010b42157c06e813d08720452058c8ab037a15dc23540ad99020002054c5a5149d0296000800f21ba04947e4851902d61682050c0010103437480b406f800207141c185ed02550176052806f0141016e28b805b00ba10e40408c9715410206040856f1ff2152a053c00111560dcc02d81c30a3218243088416814b00041be83731cb214444998125094a1d0c2a281350ba1028600083731cb224cc09284a50b3e316c29a409f8002004402f82091ac2129c7df918a80231d7c01e8010813b00041008ff1085203742d0401f992e027400f84cf008e0aca04ec001192e0224250874300b90226000805f008e137c6b085a109c213a407c405980020dcc02c83e7086a3aec748405d80ba325c21c909a81070164568401f8002017421c82d9213617e400f87430b46157a03bc33b000101ae00085e11ab6363c02e812507ca0824455893305fa21ac15a8bff231609e408d84891862171c035881b0bc9006600b801880e30484000406f800201b41b98e59126604942cf84e480db00041c185e70a01007600e8000809f000428885db082e0dcc72c8e1d0c120126000859f0091012e32988be809310e41c384148063))) (q (ReplayFast.packedGroup 6 0x49c009811f181611240a3400d80a6002c0068843072a15b478987c50046003c2b9825902463b842008161143e28846cc8f590c6225544f886350fe606c42ba8ab9099500360058843072a3c4c3e2878d0046003c05681231eb20874008836706da01dc26580ef017d0016000800b00a612f478987c501663c3400286850c76279c43d878d0f2e1e5450f8a1d1a72265c0568f590c620d54537800d1ba605e4248400d801632cc3e285a500ca056409a839f07f20e843749056800b1244005805300023c340028dd30c92045c1ca84bd1e261f14059800d1ab2366434183ff080215cc070812a801b014c0058001016600146e98117072a3c3426884bd1e261f143c687970f2a02b47ac8631043a0034265836d002205942fc82b901c202240b78017033211e2008c3950ae609646af400d800202cc78984bd01fe026c006816502ba17e4070400d80a6002c6598649072a1f14031857304b23b8446783c9007e287c020895511e641a404c80c2800b124400080b3094600842f180051546046a005c38b000301ec6ce8495000203dc008800d00161e840b280151156006400d8e570fae03140de86771c3e023c06086df0136136a00dc8ab02ca1e8407b8783060a001c141835b07be110421d85930a1600ea00cc00b001a0004008801511561e8407b80850032395c20981bd0cee042422d86dd027620240ad8176803322ac0b2800705060f7c220843b0b2600dc09e86dc802b014c65980f71ba618fc2d2839d1e263c3434282e1134a282c4df8289200a3b4435a815f0231004624a84910002002c0488f59025a132c3d08c5b09d6010c25e8741001a3c4c03588431e1a0e54342821d06da00443e18e5710f6031450f886b125a3fb2008c783000e3d5c1ef8ad3022600da000c4950922014c00581571eb2003400a8dd30c7e16942b98f13097a1e8400c801b108600441ca825909d60144200821d0e820004265804306da06c4121895312523fb4216400180a622ac6e9863f0b4a07142f68001003e1a0c36d89b10b3205da00dc0531966374c31f86ef1e261fa4786868513ce006c43d816d053e13ac51183c90ae2271c76440198016055c7ac800d002a374c2b98f13097a00644218011072a096427580510039007e0298cb3080222ac04d81c500de038c07990690622254c4aa82f71342117c1df81d6803b32cc029821d0802169400e84cb06da06c45fe89530dd6269c50689611eee02d200ec0531156026c0e2806f01c603cc834831112a60bdc50686f108bd00666598053097a3c4c3e887cf00161e840ab8f59001a00546e9863f0b4a15cc7868685003613ac3a080191352255476385b708ee1c540f18843072a096410e8d0520d20b54080827f0305006e0298cb31e1a374c31f875f1e9611dc0158ab4802b125424885730016210c035806d072a096478680150995005e08a83b702860374097805e801b124424a80e500a632cc2b9800d1ba6002c0ab8f590dde3c4c25e87e910860e5412c821d0802005c5f98cef143a0db450689610996012c7bb802d1e1a40142b8851d0035005e00587a1001a055c7ac8f13097a1f0c3e787d10f0a1e0c0d282710a1210e400b856d005a027c28c80af0b41005e6598053024615cc4218395080209646e984bd1e1a192400d84cb0362254c4ac8955141a25844e3801715ae0eac16d86830156007c486809d012e04e200dc09b0195003600580db00da3c3400684ca802b002c0ab8f5906da12f410e8f130fd210047338cef12ae25543e787d1125e287c3d08e0918b601cc27589430e82114a006c00b00ba039c029800b02ae3d641ca836d097a087478987e90ae609642008e6719de254c4ab89550f9e1f445068961125e287c3d08f771c12316c04584eb0e82093a005c49509220054012800b003600cc0068053196614dc2758dd30b4a18fc25e84a91eb21cec35586e30fd2210c1ca80310996007401a89e9156a1e64189802f135500c607b808502ca22ac04d89b10b26023a006c0f700aa01342f4803d0b3603dc4558165010a03244e586df001a13040e1805f0a7e1e42012c00b003600cc0308490803b00746e9401b892200947ac80150036374c2d28573001612f425486e31e26210c1ca8259080208744d08bfd12a60d9c1b690690996038c25a805100dd00be4c6802e804b005400d800b097a12440298dd30b4a18fc45584a91e26210c12c80310d0600d44eb87372126150c01240359ba6343c275403180a632cc2d284a90dc6096448e89b50c7e15cc05b80650f861f3c3e881310266275c0c984eb02821ce44b6401d991613aa00dc491001603c42658573115612f425486e31e26210c2f0839504b20514200801b1eb21cec10e81b112ae24bc4ef8d450f86387407484eb093e093c171881e8037210c068801a8017014c659801509523c4c25e8f0d003a0e7407b800b1ba60b844d28a0b200a43b43cd803080173c3434284a90dc6002c1ca80351eb21cec02787c3009203b2027cf0710f5012602986850f1a38743d390f301b2287473e8170806b03dc04a810d1cae104c0848195021d007600a8f0d1e261a1400e8dd30b4a045c297402b9352006200ec5731e26005478684bd003a3d6408b839504b2021c2658491024205cc05d853f031100760298cb30ae612a400a8f0d0c763c4c34284bd0476) (q (ReplayFast.packedGroup 4 0x24c070804702ea05bc094808c801300040058053196612f41ca821d000613ac78987c5016615cc0088ee106ce0db450e8a211446132c50689f1138e02841528f0d05ca19242388d42800f0e540368149099616741b6801102ca0ae2002c0531966002c00080b302223c4c00184eb01d601c46e98117097a15cc1ca8ee1143a1f1439e8a1f1a7225bc50684930542001402d8f0c800b014c5068649200a1e3421640038922002c0008053097a045c1ca80b301aa3d6410e8631001a00140078dd30c7e134478987c5000e41ec0018d9914221a2c34684071a72019c08e400780a6002c00080050bd212f405980d50c623d64006800f1ba618fc2d28117072a134478987c50f1a1e5c3ca801302ca122400484cb009a0db400b8a1f10fa00541ff84a10b2a001c2a784f4802f002c7ac821d0c62255469c8d450e4a12c48668362802b002c65987c50422074c43e80d307fe064c0138a810071002607b809b0012057425d81548027002c0298cb30f2a1e5c1ca821d0f8a15cc12c8ee1119e231450f8a1d07921ba469c899700721c944c08556801f00042f784a30be601e40b48c97214603642e9400d800212f40598005001a130c000800f0246058431780a5024a020c093801300b2013438480d70d821b1427e40138246042c0b181250106) (ReplayFast.packedGroup 3 0x3d84951b3a1244000800b00a602cc00184bd09d6001408b8007097e05341ca8f59043a014439e8f130f8a00346e980090b4a18fc03a80f71e1a003c08483ff19be21f2007c00f01f6028406e400f80a6374c27583670136132c06e804301fa078c126892b134e2834054400d80a6002c05e80451e19001e005805319660e5439e8f130f8a044406880710ae6374c770863f00ea287c4678f0d135234e424883c712de02043064005822e130c0058001097a00147ac8117072a08740598003097e05340288f130f8a001c6e980090052059405185f90572)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466332 : (runProg 6 (evenMask 217) (s2466332,get4 s2466332 0) p2466332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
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
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h32 h43 h44 h58 h59 h60 h61 h64 h117 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466332 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2888,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z880,Z3841,Z880,Z880⟩,Z1547,Z2267⟩,⟨⟨(R u71 Z312 71),(R (R Z3236 u59 59) u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u117 Z1039 117),Z3957,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1699,Z2381⟩,⟨⟨Z529,Z3436,Z529,Z529⟩,⟨Z1210,Z4037,Z1210,Z1210⟩,Z1857,(R Z2565 u58 58)⟩,⟨⟨(R u7 Z688 7),Z3644,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1412,Z4107,Z1412,Z1412⟩,Z2025,(R u117 Z2742 117)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2908,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z913,Z3884,Z913,Z913⟩,Z1575,(R Z2302 u61 61)⟩,⟨⟨(R u1 Z379 1),Z3305,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1086 70),Z3978,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1731,Z2422⟩,⟨⟨Z570,Z3491,Z570,Z570⟩,⟨Z1275,Z4054,Z1275,Z1275⟩,(R u6 Z1912 6),(R Z2616 u59 59)⟩,⟨⟨(R u71 Z727 71),Z3697,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1434,(R Z4125 u43 43),Z1434,Z1434⟩,Z2061,(R u117 Z2780 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u123 (R u121 Z3040 121) 123),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z955,Z3917,Z955,Z955⟩,Z1621,Z2336⟩,⟨⟨Z440,Z3327,Z440,Z440⟩,⟨(R u7 Z1122 7),Z3999,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1777,Z2467⟩,⟨⟨Z613,Z3546,Z613,Z613⟩,⟨(R (R Z1320 u89 89) u122 122),Z4071,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1950 70),Z2657⟩,⟨⟨Z778,Z3759,Z778,Z778⟩,⟨Z1486,(R Z4144 u60 60),Z1486,Z1486⟩,Z2154,Z2805⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z994,Z3936,Z994,Z994⟩,Z1640,Z2361⟩,⟨⟨Z472,Z3380,Z472,Z472⟩,⟨Z1158,(R Z4019 u32 32),Z1158,Z1158⟩,Z1828,Z2487⟩,⟨⟨(R u6 Z648 6),Z3591,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u123 Z1367 123),Z4089,(R u123 Z1367 123),(R u123 Z1367 123)⟩,(R u71 Z1991 71),Z2686⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3791,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1516,(R Z4166 u60 60),Z1516,Z1516⟩,Z2250,(R u117 Z2845 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2892,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z889,Z3868,Z889,Z889⟩,Z1553,Z2272⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3247,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u117 Z1048 117),Z3963,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1707,Z2392⟩,⟨⟨Z539,Z3443,Z539,Z539⟩,⟨(R u57 Z1220 57),Z4041,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1880,Z2580⟩,⟨⟨(R u7 Z697 7),Z3653,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1416,Z4112,Z1416,Z1416⟩,Z2035,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z2926 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z926,Z3897,Z926,Z926⟩,Z1581,Z2317⟩,⟨⟨(R u65 Z396 65),Z3309,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1095 70),Z3985,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1742,Z2434⟩,⟨⟨Z577,Z3508,Z577,Z577⟩,⟨Z1283,Z4059,Z1283,Z1283⟩,(R u6 Z1921 6),(R u123 Z2625 123)⟩,⟨⟨Z735,Z3710,Z735,Z735⟩,⟨(R Z1453 u61 61),(R Z4130 u43 43),(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u57 Z2074 57),(R u117 Z2784 117)⟩⟩,⟨⟨⟨Z164,(R u123 Z3084 123),Z164,Z164⟩,⟨Z973,Z3921,Z973,Z973⟩,Z1626,Z2341⟩,⟨⟨Z450,Z3335,Z450,Z450⟩,⟨(R u7 Z1129 7),Z4003,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1795,Z2471⟩,⟨⟨Z622,Z3566,Z622,Z622⟩,⟨Z1328,Z4076,Z1328,Z1328⟩,(R u7 Z1962 7),Z2666⟩,⟨⟨Z787,Z3763,Z787,Z787⟩,⟨Z1491,Z4149,Z1491,Z1491⟩,(R (R Z2164 u105 105) u122 122),Z2813⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3200,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1000,Z3942,Z1000,Z1000⟩,(R u1 Z1655 1),Z2366⟩,⟨⟨(R Z496 u43 43),Z3386,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R Z1184 u32 32),Z4023,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1839,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z661 70),Z3598,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1377,(R Z4093 u32 32),Z1377,Z1377⟩,(R u71 Z1999 71),Z2690⟩,⟨⟨Z854,Z3823,Z854,Z854⟩,Z1520,Z2254,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2897,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z896,Z3876,Z896,Z896⟩,Z1562,Z2276⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3261 u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1065 6),Z3968,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1718,Z2409⟩,⟨⟨Z554,Z3470,Z554,Z554⟩,⟨(R u57 Z1229 57),Z4046,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u117 Z1886 117),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u7 Z704 7),Z3661,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1420,Z4116,Z1420,Z1420⟩,Z2043,Z2765⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u123 (R u121 Z3026 121) 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z937,Z3908,Z937,Z937⟩,Z1585,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z421,Z3313,Z421,Z421⟩,⟨(R u70 Z1102 70),(R Z3989 u32 32),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1746,Z2450⟩,⟨⟨Z590,Z3514,Z590,Z590⟩,⟨(R Z1294 u58 58),Z4063,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1935 70),(R u123 Z2640 123)⟩,⟨⟨Z752,Z3733,Z752,Z752⟩,⟨Z1462,Z4134,Z1462,Z1462⟩,Z2117,(R u117 Z2788 117)⟩⟩,⟨⟨⟨Z190,(R u123 Z3088 123),Z190,Z190⟩,⟨Z977,Z3925,Z977,Z977⟩,Z1630,Z2346⟩,⟨⟨Z457,Z3351,Z457,Z457⟩,⟨(R u71 Z1144 71),(R Z4010 u60 60),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1799,Z2478⟩,⟨⟨(R Z630 u69 69),Z3572,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1346 u59 59),(R Z4080 u43 43),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1971 7),Z2677⟩,⟨⟨(R u1 Z798 1),Z3778,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1505 u32 32),Z4154,(R Z1505 u32 32),(R Z1505 u32 32)⟩,(R (R Z2168 u105 105) u122 122),Z2824⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3207 u122 122) u125 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1004,Z3948,Z1004,Z1004⟩,(R u65 Z1673 65),Z2371⟩,⟨⟨Z506,Z3412,Z506,Z506⟩,⟨Z1191,(R Z4029 u60 60),Z1191,Z1191⟩,Z1844,Z2547⟩,⟨⟨(R u70 Z670 70),Z3613,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1401 u32 32) u60 60),(R Z4098 u32 32),(R (R Z1401 u32 32) u60 60),(R (R Z1401 u32 32) u60 60)⟩,(R u71 Z2004 71),Z2694⟩,⟨⟨Z863,Z3829,Z863,Z863⟩,Z1526,Z2258,Z2871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2903,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z903,Z3880,Z903,Z903⟩,Z1566,(R Z2297 u61 61)⟩,⟨⟨(R u1 Z370 1),Z3301,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1073 6),(R Z3974 u60 60),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1724,Z2413⟩,⟨⟨Z565,Z3479,Z565,Z565⟩,⟨Z1269,(R Z4050 u32 32),Z1269,Z1269⟩,(R u117 Z1895 117),Z2594⟩,⟨⟨(R u71 Z720 71),Z3689,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1425,Z4121,Z1425,Z1425⟩,Z2051,Z2770⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u123 (R u121 Z3036 121) 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z950,Z3912,Z950,Z950⟩,Z1617,Z2331⟩,⟨⟨Z431,Z3319,Z431,Z431⟩,⟨(R u7 Z1113 7),(R Z3995 u43 43),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1772 u43 43),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z602 u5 5),Z3521,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1312,(R Z4067 u43 43),Z1312,Z1312⟩,(R u70 Z1944 70),Z2650⟩,⟨⟨Z771,Z3746,Z771,Z771⟩,⟨(R Z1478 u125 125),Z4139,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2140 u44 44) u58 58),Z2793⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3104 u122 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z984,Z3931,Z984,Z984⟩,Z1636,Z2357⟩,⟨⟨Z466,Z3373,Z466,Z466⟩,⟨(R u71 Z1152 71),Z4015,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1823 u44 44),Z2483⟩,⟨⟨(R u6 Z641 6),Z3578,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1356,Z4084,Z1356,Z1356⟩,(R u7 Z1977 7),Z2681⟩,⟨⟨Z814,Z3784,Z814,Z814⟩,⟨Z1511,(R Z4162 u60 60),Z1511,Z1511⟩,Z2214,(R u117 Z2836 117)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3231,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1031,Z3952,Z1031,Z1031⟩,Z1694,Z2377⟩,⟨⟨Z521,Z3425,Z521,Z521⟩,⟨Z1200,Z4033,Z1200,Z1200⟩,Z1849,Z2557⟩,⟨⟨(R u70 Z677 70),Z3633,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1407,(R Z4103 u43 43),Z1407,Z1407⟩,Z2017,Z2699⟩,⟨⟨Z873,Z3835,Z873,Z873⟩,Z1531,Z2263,(R Z2884 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2889,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z882,Z3854,Z882,Z882⟩,Z1549,Z2268⟩,⟨⟨(R u71 Z313 71),(R (R Z3237 u59 59) u61 61),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1041,(R Z3959 u43 43),Z1041,Z1041⟩,Z1701,Z2382⟩,⟨⟨Z530,Z3437,Z530,Z530⟩,⟨Z1212,(R Z4038 u43 43),Z1212,Z1212⟩,(R (R Z1875 u5 5) u53 53),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z691 7),Z3645,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1413,Z4109,Z1413,Z1413⟩,Z2028,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2909,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z916,Z3885,Z916,Z916⟩,Z1576,Z2304⟩,⟨⟨(R u1 Z385 1),Z3306,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1089 70),Z3981,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1733,Z2424⟩,⟨⟨Z574,Z3495,Z574,Z574⟩,⟨Z1277,Z4055,Z1277,Z1277⟩,(R u6 Z1915 6),(R Z2618 u59 59)⟩,⟨⟨(R u71 Z729 71),Z3703,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1450 u61 61),(R Z4126 u43 43),(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2063,(R u117 Z2781 117)⟩⟩,⟨⟨⟨Z161,(R u123 (R u121 Z3041 121) 123),Z161,Z161⟩,⟨Z962,Z3918,Z962,Z962⟩,Z1623,Z2337⟩,⟨⟨Z442,Z3328,Z442,Z442⟩,⟨(R u7 Z1124 7),Z4000,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1778,Z2468⟩,⟨⟨Z616,Z3550,Z616,Z616⟩,⟨(R Z1321 u122 122),Z4073,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1951 70),Z2659⟩,⟨⟨Z781,Z3760,Z781,Z781⟩,⟨Z1487,Z4145,Z1487,Z1487⟩,Z2156,Z2806⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z995,Z3937,Z995,Z995⟩,(R u1 Z1644 1),Z2362⟩,⟨⟨Z474,Z3382,Z474,Z474⟩,⟨Z1163,Z4020,Z1163,Z1163⟩,Z1830,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z650 6),Z3593,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u123 Z1368 123),(R Z4090 u32 32),(R u123 Z1368 123),(R u123 Z1368 123)⟩,(R u71 Z1993 71),Z2687⟩,⟨⟨Z845,Z3792,Z845,Z845⟩,⟨Z1517,Z4167,Z1517,Z1517⟩,Z2251,(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2893,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z892,Z3873,Z892,Z892⟩,(R Z1555 u32 32),Z2273⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u123 Z3255 123),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),Z3965,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1710,Z2396⟩,⟨⟨Z548,Z3445,Z548,Z548⟩,⟨(R u57 Z1223 57),Z4042,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u117 Z1881 117),Z2583⟩,⟨⟨(R u7 Z700 7),Z3654,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1417,(R Z4113 u43 43),Z1417,Z1417⟩,Z2038,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2927 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z928,Z3901,Z928,Z928⟩,Z1582,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u65 Z399 65),Z3310,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1097 70),Z3986,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1743,Z2435⟩,⟨⟨Z578,Z3509,Z578,Z578⟩,⟨(R Z1291 u58 58),(R Z4060 u60 60),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1923 6),(R u123 Z2637 123)⟩,⟨⟨Z739,Z3712,Z739,Z739⟩,⟨(R Z1454 u61 61),(R Z4131 u43 43),(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u57 Z2081 57),(R u117 Z2785 117)⟩⟩,⟨⟨⟨Z187,(R u123 Z3085 123),Z187,Z187⟩,⟨Z974,Z3922,Z974,Z974⟩,Z1627,Z2342⟩,⟨⟨Z451,Z3337,Z451,Z451⟩,⟨(R u7 Z1130 7),Z4004,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1796,Z2473⟩,⟨⟨Z625,Z3568,Z625,Z625⟩,⟨Z1333,(R Z4077 u32 32),Z1333,Z1333⟩,(R u7 Z1965 7),Z2674⟩,⟨⟨Z789,Z3765,Z789,Z789⟩,⟨Z1499,(R Z4150 u60 60),Z1499,Z1499⟩,(R Z2165 u105 105),Z2814⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3204,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1001,Z3943,Z1001,Z1001⟩,(R u1 Z1659 1),Z2367⟩,⟨⟨Z501,Z3388,Z501,Z501⟩,⟨(R Z1187 u32 32),Z4025,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1841,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z664 70),Z3602,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1378,(R Z4094 u32 32),Z1378,Z1378⟩,(R u71 Z2000 71),Z2691⟩,⟨⟨Z856,Z3826,Z856,Z856⟩,Z1522,Z2255,Z2860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2898,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z3877,Z898,Z898⟩,Z1563,Z2277⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3294,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1067 6),Z3971,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1720,Z2410⟩,⟨⟨Z555,Z3471,Z555,Z555⟩,⟨(R u57 Z1232 57),Z4047,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1889,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u7 Z706 7),Z3663,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1421,Z4117,Z1421,Z1421⟩,Z2045,Z2766⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u123 (R u121 Z3027 121) 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z945,Z3909,Z945,Z945⟩,Z1586,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z424,Z3315,Z424,Z424⟩,⟨(R u70 Z1103 70),(R Z3990 u32 32),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1749,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z596,Z3515,Z596,Z596⟩,⟨(R Z1295 u58 58),(R Z4064 u32 32),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1938 70),(R Z2643 u113 113)⟩,⟨⟨(R Z760 u32 32),Z3735,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1468,Z4136,Z1468,Z1468⟩,Z2124,Z2790⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3095,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z978,Z3926,Z978,Z978⟩,Z1633,Z2348⟩,⟨⟨Z459,Z3352,Z459,Z459⟩,⟨(R u71 Z1146 71),Z4011,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1800,Z2479⟩,⟨⟨Z633,Z3574,Z633,Z633⟩,⟨(R Z1348 u59 59),Z4081,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1973 7),Z2678⟩,⟨⟨(R u1 Z802 1),Z3780,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1508,(R Z4155 u60 60),Z1508,Z1508⟩,(R Z2169 u122 122),(R u117 Z2833 117)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3209 u122 122) u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1009,Z3949,Z1009,Z1009⟩,(R u65 Z1679 65),Z2372⟩,⟨⟨Z507,Z3415,Z507,Z507⟩,⟨Z1194,Z4030,Z1194,Z1194⟩,Z1846,Z2548⟩,⟨⟨(R u70 Z673 70),Z3620,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1402,(R (R Z4099 u32 32) u60 60),Z1402,Z1402⟩,Z2005,Z2695⟩,⟨⟨Z866,Z3830,Z866,Z866⟩,Z1528,Z2260,(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2904,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z905,Z3881,Z905,Z905⟩,Z1569,(R Z2299 u61 61)⟩,⟨⟨(R u1 Z373 1),Z3302,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1074 6),Z3975,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1725,Z2415⟩,⟨⟨Z566,Z3481,Z566,Z566⟩,⟨Z1271,Z4051,Z1271,Z1271⟩,(R Z1900 u69 69),Z2601⟩,⟨⟨(R u71 Z721 71),Z3690,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1426,Z4122,Z1426,Z1426⟩,Z2054,Z2771⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u123 (R u121 Z3037 121) 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z951,(R Z3913 u32 32),Z951,Z951⟩,Z1618,Z2332⟩,⟨⟨Z433,Z3320,Z433,Z433⟩,⟨(R u7 Z1116 7),(R Z3996 u43 43),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1773,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z609,Z3522,Z609,Z609⟩,⟨(R (R Z1317 u89 89) u122 122),Z4068,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1946 70),Z2651⟩,⟨⟨Z772,Z3754,Z772,Z772⟩,⟨(R (R Z1479 u89 89) u125 125),Z4140,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R (R Z2141 u44 44) u58 58),Z2794⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3158,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z986,Z3932,Z986,Z986⟩,Z1637,Z2358⟩,⟨⟨Z468,Z3375,Z468,Z468⟩,⟨(R u71 Z1153 71),Z4016,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1824 u44 44),Z2484⟩,⟨⟨(R u6 Z642 6),Z3579,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u123 Z1358 123),Z4086,(R u123 Z1358 123),(R u123 Z1358 123)⟩,(R u7 Z1978 7),Z2683⟩,⟨⟨(R u65 Z821 65),Z3786,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1512,Z4163,Z1512,Z1512⟩,(R u123 Z2215 123),Z2838⟩⟩,⟨⟨⟨(R u71 Z309 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u117 Z1034 117),(R Z3953 u32 32),(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1695,Z2378⟩,⟨⟨Z525,Z3432,Z525,Z525⟩,⟨Z1202,Z4034,Z1202,Z1202⟩,Z1850,Z2560⟩,⟨⟨(R u70 Z679 70),Z3635,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1408,Z4104,Z1408,Z1408⟩,Z2019,(R u117 Z2729 117)⟩,⟨⟨Z875,Z3837,Z875,Z875⟩,Z1532,Z2264,(R Z2885 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2890,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z884,Z3861,Z884,Z884⟩,Z1550,Z2269⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u123 Z3242 123),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u117 Z1043 117),(R Z3960 u43 43),(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1704,Z2385⟩,⟨⟨Z533,Z3439,Z533,Z533⟩,⟨Z1213,Z4039,Z1213,Z1213⟩,(R (R Z1876 u5 5) u53 53),(R Z2567 u58 58)⟩,⟨⟨(R u7 Z694 7),Z3651,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1414,(R Z4110 u60 60),Z1414,Z1414⟩,Z2033,(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2910,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z924,Z3886,Z924,Z924⟩,Z1578,Z2306⟩,⟨⟨(R u1 Z386 1),Z3307,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1091 70),Z3982,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1736,Z2432⟩,⟨⟨Z575,Z3500,Z575,Z575⟩,⟨Z1280,Z4056,Z1280,Z1280⟩,(R u6 Z1918 6),(R Z2619 u59 59)⟩,⟨⟨(R u71 Z730 71),Z3707,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1451 u61 61),(R Z4128 u43 43),(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u57 Z2070 57),(R u117 Z2782 117)⟩⟩,⟨⟨⟨Z162,(R u123 Z3050 123),Z162,Z162⟩,⟨Z965,(R Z3919 u43 43),Z965,Z965⟩,Z1624,Z2339⟩,⟨⟨Z443,Z3331,Z443,Z443⟩,⟨(R u7 Z1126 7),Z4001,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1783,Z2469⟩,⟨⟨Z618,Z3563,Z618,Z618⟩,⟨Z1322,(R Z4074 u60 60),Z1322,Z1322⟩,Z1952,Z2660⟩,⟨⟨Z784,Z3761,Z784,Z784⟩,⟨Z1488,Z4146,Z1488,Z1488⟩,Z2158,Z2811⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3183 u58 58) u61 61),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z998,Z3938,Z998,Z998⟩,(R u1 Z1647 1),Z2363⟩,⟨⟨Z477,Z3384,Z477,Z477⟩,⟨Z1170,Z4021,Z1170,Z1170⟩,Z1836,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z651 6),Z3595,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1369 u89 89),(R Z4091 u32 32),(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u71 Z1994 71),Z2688⟩,⟨⟨Z847,Z3816,Z847,Z847⟩,Z1518,Z2252,(R u117 Z2847 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2895,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z894,Z3874,Z894,Z894⟩,(R Z1558 u32 32),Z2274⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u123 Z3256 123),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1057,Z3966,Z1057,Z1057⟩,Z1715,Z2398⟩,⟨⟨(R Z551 u44 44),Z3446,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 Z1225 57),Z4044,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1883,Z2586⟩,⟨⟨(R u7 Z701 7),Z3656,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1418,Z4114,Z1418,Z1418⟩,Z2040,Z2753⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2928 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z929,Z3902,Z929,Z929⟩,Z1583,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u65 Z405 65),Z3311,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1099 70),Z3987,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1744,Z2437⟩,⟨⟨Z579,Z3510,Z579,Z579⟩,⟨(R Z1292 u58 58),Z4061,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1924 6),(R u123 Z2638 123)⟩,⟨⟨Z743,Z3713,Z743,Z743⟩,⟨Z1456,Z4132,Z1456,Z1456⟩,(R u57 Z2083 57),(R u117 Z2786 117)⟩⟩,⟨⟨⟨Z188,(R u123 Z3086 123),Z188,Z188⟩,⟨Z975,Z3923,Z975,Z975⟩,Z1628,Z2343⟩,⟨⟨Z453,Z3339,Z453,Z453⟩,⟨(R u71 Z1139 71),Z4007,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1797,Z2475⟩,⟨⟨(R Z627 u69 69),Z3569,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1344 u59 59),Z4078,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1967 7),Z2675⟩,⟨⟨Z792,Z3775,Z792,Z792⟩,⟨Z1500,Z4151,Z1500,Z1500⟩,(R (R Z2166 u105 105) u122 122),Z2815⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3205 u122 122) u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1002,Z3945,Z1002,Z1002⟩,Z1661,Z2368⟩,⟨⟨Z503,Z3390,Z503,Z503⟩,⟨(R Z1189 u32 32),Z4026,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1842,(R Z2511 u53 53)⟩,⟨⟨(R u70 Z667 70),Z3603,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1383,(R Z4095 u32 32),Z1383,Z1383⟩,(R u71 Z2002 71),Z2692⟩,⟨⟨Z858,Z3827,Z858,Z858⟩,Z1523,Z2256,Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2899,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z900,Z3878,Z900,Z900⟩,Z1564,Z2280⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3298,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1069 6),Z3972,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1721,Z2411⟩,⟨⟨Z560,Z3472,Z560,Z560⟩,⟨(R u57 Z1234 57),Z4048,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u117 Z1890 117),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z714 71),Z3670,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1422,Z4119,Z1422,Z1422⟩,Z2048,Z2767⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u123 (R u121 Z3028 121) 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z947,Z3910,Z947,Z947⟩,Z1614,Z2329⟩,⟨⟨Z425,Z3317,Z425,Z425⟩,⟨Z1105,Z3993,Z1105,Z1105⟩,Z1752,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z599,Z3517,Z599,Z599⟩,⟨Z1306,Z4065,Z1306,Z1306⟩,(R u70 Z1940 70),Z2647⟩,⟨⟨(R Z763 u32 32),Z3737,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨(R (R Z1476 u89 89) u125 125),(R Z4137 u60 60),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2126,Z2791⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3096,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z979,Z3927,Z979,Z979⟩,Z1634,Z2351⟩,⟨⟨Z460,Z3353,Z460,Z460⟩,⟨(R u71 Z1148 71),Z4013,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1820 u44 44),Z2481⟩,⟨⟨(R u6 Z635 6),Z3575,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1354,Z4082,Z1354,Z1354⟩,(R u7 Z1974 7),Z2679⟩,⟨⟨(R u1 Z804 1),Z3782,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1509,Z4156,Z1509,Z1509⟩,(R u123 Z2202 123),(R u117 Z2834 117)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3210 u122 122),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3950,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R (R Z1687 u105 105) u113 113),Z2374⟩,⟨⟨Z510,Z3417,Z510,Z510⟩,⟨Z1196,Z4031,Z1196,Z1196⟩,Z1847,Z2553⟩,⟨⟨(R u70 Z674 70),Z3621,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1403,(R Z4100 u32 32),Z1403,Z1403⟩,Z2011,Z2697⟩,⟨⟨Z868,Z3831,Z868,Z868⟩,Z1529,Z2261,(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2906,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,Z3882,Z907,Z907⟩,Z1570,(R Z2300 u61 61)⟩,⟨⟨(R u1 Z376 1),Z3303,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1076 6),Z3976,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1727,Z2419⟩,⟨⟨Z567,Z3483,Z567,Z567⟩,⟨Z1272,Z4052,Z1272,Z1272⟩,Z1905,Z2610⟩,⟨⟨(R u71 Z723 71),Z3691,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1428,(R Z4123 u43 43),Z1428,Z1428⟩,Z2059,(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u123 (R u121 Z3038 121) 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z952,(R Z3914 u32 32),Z952,Z952⟩,Z1619,Z2333⟩,⟨⟨Z434,Z3321,Z434,Z434⟩,⟨(R u7 Z1118 7),Z3997,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1774,Z2465⟩,⟨⟨Z610,Z3524,Z610,Z610⟩,⟨(R (R Z1318 u89 89) u122 122),Z4069,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1947 70),Z2653⟩,⟨⟨Z775,Z3756,Z775,Z775⟩,⟨(R (R Z1480 u89 89) u125 125),Z4141,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R Z2142 u58 58),Z2796⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3178,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z988,(R Z3933 u60 60),Z988,Z988⟩,Z1638,Z2359⟩,⟨⟨Z469,Z3376,Z469,Z469⟩,⟨(R u71 Z1155 71),Z4017,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1825 u44 44),Z2485⟩,⟨⟨(R u6 Z644 6),Z3582,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1365,(R Z4087 u60 60),Z1365,Z1365⟩,Z1979,Z2684⟩,⟨⟨(R u65 Z824 65),Z3787,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1513,Z4164,Z1513,Z1513⟩,(R u123 Z2216 123),Z2839⟩⟩,⟨⟨⟨(R u71 Z310 71),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1035,(R Z3954 u32 32),Z1035,Z1035⟩,Z1696,Z2379⟩,⟨⟨Z526,Z3433,Z526,Z526⟩,⟨Z1204,(R Z4035 u32 32),Z1204,Z1204⟩,Z1851,(R Z2562 u58 58)⟩,⟨⟨Z682,Z3641,Z682,Z682⟩,⟨Z1409,Z4105,Z1409,Z1409⟩,Z2022,(R u117 Z2730 117)⟩,⟨⟨Z876,Z3839,Z876,Z876⟩,Z1533,Z2265,Z2886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2891,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z886,Z3866,Z886,Z886⟩,Z1552,Z2271⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u123 Z3243 123),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u117 Z1045 117),Z3961,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1705,Z2390⟩,⟨⟨Z538,Z3441,Z538,Z538⟩,⟨Z1214,Z4040,Z1214,Z1214⟩,Z1879,Z2579⟩,⟨⟨(R u7 Z695 7),Z3652,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1415,Z4111,Z1415,Z1415⟩,Z2034,(R (R u117 Z2750 117) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2911,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z925,Z3895,Z925,Z925⟩,Z1579,Z2311⟩,⟨⟨Z391,Z3308,Z391,Z391⟩,⟨(R u70 Z1093 70),Z3984,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1741,Z2433⟩,⟨⟨Z576,Z3501,Z576,Z576⟩,⟨Z1281,Z4057,Z1281,Z1281⟩,(R u6 Z1920 6),(R Z2620 u59 59)⟩,⟨⟨(R u71 Z732 71),Z3708,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1452 u61 61),(R (R Z4129 u43 43) u60 60),(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u57 Z2072 57),(R u117 Z2783 117)⟩⟩,⟨⟨⟨Z163,(R u123 Z3083 123),Z163,Z163⟩,⟨Z966,(R Z3920 u43 43),Z966,Z966⟩,Z1625,Z2340⟩,⟨⟨Z448,Z3333,Z448,Z448⟩,⟨(R u7 Z1127 7),Z4002,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1794,Z2470⟩,⟨⟨Z619,Z3564,Z619,Z619⟩,⟨Z1327,Z4075,Z1327,Z1327⟩,Z1958,Z2663⟩,⟨⟨Z786,Z3762,Z786,Z786⟩,⟨Z1490,Z4147,Z1490,Z1490⟩,Z2161,Z2812⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3198,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z999,Z3939,Z999,Z999⟩,(R u1 Z1650 1),Z2365⟩,⟨⟨Z480,Z3385,Z480,Z480⟩,⟨Z1176,(R Z4022 u43 43),Z1176,Z1176⟩,Z1837,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z653 6),Z3596,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1375,(R (R Z4092 u32 32) u43 43),Z1375,Z1375⟩,(R u71 Z1997 71),Z2689⟩,⟨⟨Z849,Z3817,Z849,Z849⟩,Z1519,Z2253,Z2857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2896,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z895,Z3875,Z895,Z895⟩,Z1561,Z2275⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3257,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1063 6),Z3967,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1716,(R Z2404 u43 43)⟩,⟨⟨(R Z553 u44 44),Z3469,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 Z1226 57),(R Z4045 u60 60),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u117 Z1884 117),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u7 Z703 7),Z3658,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1419,Z4115,Z1419,Z1419⟩,Z2042,Z2764⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z931,Z3906,Z931,Z931⟩,Z1584,(R Z2326 u125 125)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3312,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1100 70),Z3988,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1745,Z2439⟩,⟨⟨Z580,Z3512,Z580,Z580⟩,⟨(R Z1293 u58 58),Z4062,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1925 6),Z2639⟩,⟨⟨Z746,Z3715,Z746,Z746⟩,⟨Z1457,Z4133,Z1457,Z1457⟩,(R Z2086 u43 43),(R u117 Z2787 117)⟩⟩,⟨⟨⟨Z189,(R u123 Z3087 123),Z189,Z189⟩,⟨Z976,Z3924,Z976,Z976⟩,Z1629,Z2345⟩,⟨⟨Z454,Z3341,Z454,Z454⟩,⟨(R u71 Z1142 71),(R Z4009 u60 60),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1798,Z2476⟩,⟨⟨(R Z628 u69 69),Z3570,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1345 u59 59),Z4079,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1968 7),Z2676⟩,⟨⟨(R u1 Z795 1),Z3776,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1502 u32 32),Z4152,(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R (R Z2167 u105 105) u122 122),Z2823⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3206 u122 122) u125 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1003,Z3946,Z1003,Z1003⟩,(R u65 Z1670 65),Z2369⟩,⟨⟨Z504,Z3407,Z504,Z504⟩,⟨Z1190,Z4028,Z1190,Z1190⟩,Z1843,Z2541⟩,⟨⟨(R u70 Z668 70),Z3610,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1389,(R Z4096 u32 32),Z1389,Z1389⟩,(R u71 Z2003 71),Z2693⟩,⟨⟨Z860,Z3828,Z860,Z860⟩,Z1525,Z2257,Z2865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2902,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z902,Z3879,Z902,Z902⟩,Z1565,Z2283⟩,⟨⟨Z368,Z3299,Z368,Z368⟩,⟨(R u6 Z1071 6),(R Z3973 u60 60),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1722,Z2412⟩,⟨⟨Z564,Z3477,Z564,Z564⟩,⟨(R u57 Z1235 57),Z4049,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u117 Z1892 117),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z717 71),Z3680,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1423,(R Z4120 u60 60),Z1423,Z1423⟩,Z2049,Z2768⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u123 (R u121 Z3029 121) 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z949,Z3911,Z949,Z949⟩,Z1615,Z2330⟩,⟨⟨Z427,Z3318,Z427,Z427⟩,⟨Z1110,Z3994,Z1110,Z1110⟩,(R Z1768 u43 43),(R Z2459 u64 64)⟩,⟨⟨(R Z601 u5 5),Z3519,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1309,Z4066,Z1309,Z1309⟩,(R u70 Z1941 70),Z2648⟩,⟨⟨Z768,Z3739,Z768,Z768⟩,⟨(R (R Z1477 u89 89) u125 125),Z4138,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R (R Z2138 u44 44) u58 58),Z2792⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3098,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z980,Z3928,Z980,Z980⟩,Z1635,Z2356⟩,⟨⟨Z463,Z3372,Z463,Z463⟩,⟨(R u71 Z1150 71),Z4014,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1822,Z2482⟩,⟨⟨(R u6 Z638 6),Z3577,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u123 Z1355 123),Z4083,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u7 Z1976 7),Z2680⟩,⟨⟨(R u1 Z811 1),Z3783,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1510,Z4157,Z1510,Z1510⟩,(R u123 Z2206 123),(R u117 Z2835 117)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3211,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3951,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1693,Z2376⟩,⟨⟨Z516,Z3424,Z516,Z516⟩,⟨Z1198,Z4032,Z1198,Z1198⟩,Z1848,Z2554⟩,⟨⟨(R u70 Z676 70),Z3623,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1406,(R Z4101 u32 32),Z1406,Z1406⟩,Z2016,Z2698⟩,⟨⟨Z872,Z3833,Z872,Z872⟩,Z1530,Z2262,(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2907,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z911,Z3883,Z911,Z911⟩,Z1572,(R Z2301 u61 61)⟩,⟨⟨(R u1 Z377 1),Z3304,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1077 6),Z3977,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1730,Z2421⟩,⟨⟨Z569,Z3488,Z569,Z569⟩,⟨Z1274,(R Z4053 u43 43),Z1274,Z1274⟩,(R u6 Z1909 6),(R Z2615 u59 59)⟩,⟨⟨(R u71 Z726 71),Z3696,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1431,(R Z4124 u43 43),Z1431,Z1431⟩,Z2060,(R Z2778 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u123 (R u121 Z3039 121) 123),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z953,Z3916,Z953,Z953⟩,Z1620,Z2335⟩,⟨⟨Z437,Z3324,Z437,Z437⟩,⟨(R u7 Z1120 7),Z3998,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1775,Z2466⟩,⟨⟨Z612,Z3545,Z612,Z612⟩,⟨(R (R Z1319 u89 89) u122 122),Z4070,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1949 70),Z2654⟩,⟨⟨Z777,Z3758,Z777,Z777⟩,⟨Z1481,Z4143,Z1481,Z1481⟩,(R (R Z2143 u44 44) u58 58),Z2797⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z990,(R Z3934 u60 60),Z990,Z990⟩,Z1639,Z2360⟩,⟨⟨Z471,Z3378,Z471,Z471⟩,⟨(R u71 Z1156 71),Z4018,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1826,Z2486⟩,⟨⟨(R u6 Z647 6),Z3589,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u123 Z1366 123),Z4088,(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u71 Z1988 71),Z2685⟩,⟨⟨(R u65 Z830 65),Z3789,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1514,(R Z4165 u60 60),Z1514,Z1514⟩,(R Z2218 u105 105),(R u117 Z2844 117)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u117 Z1037 117),Z3955,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1698,Z2380⟩,⟨⟨Z527,Z3434,Z527,Z527⟩,⟨Z1207,Z4036,Z1207,Z1207⟩,Z1852,(R Z2563 u58 58)⟩,⟨⟨Z686,Z3642,Z686,Z686⟩,⟨Z1411,Z4106,Z1411,Z1411⟩,Z2023,(R u117 Z2736 117)⟩,⟨⟨Z878,Z3840,Z878,Z878⟩,Z1534,Z2266,Z2887⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466332 ok2466332)

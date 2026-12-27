import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2437947 : Store4 := (node (node (node (node (node (lf 155655) (lf 4228341807) (lf 1153060608667254972) (lf 155655)) (node (lf 5570256915) (lf 14832771277) (lf 15704342533) (lf 5570256915)) (node (lf 87045020344130017658339344) (lf 68725987057693) (lf 131952670539816) (lf 87045020344130017658339344)) (node (lf 132504104607919) (lf 495455339820105770) (lf 125358956118106) (lf 132504104607919))) (node (node (lf 1220741) (lf 141300197728433) (lf 3244301) (lf 1220741)) (node (lf 7822122132367603810436) (lf 101553901283135817486237712) (lf 16107044871) (lf 7822122132367603810436)) (node (lf 125905424130211) (lf 139103053717661) (lf 105565330604086) (lf 125905424130211)) (node (lf 103366241058964) (lf 132507057873125) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 9887797121271134814212) (lf 125908377182403) (lf 3277089) (lf 9887797121271134814212)) (node (lf 120407060603027) (lf 50583239802948) (lf 15302008932) (lf 120407060603027)) (node (lf 792726454291169416) (lf 53332622835744) (lf 117660629778496) (lf 792726454291169416)) (node (lf 279256166205636634) (lf 7449960495) (lf 279256166205636634) (lf 279256166205636634))) (node (node (lf 1695879) (lf 58829979639883) (lf 3342701) (lf 1695879)) (node (lf 12684861589) (lf 123159866687640) (lf 126454038577176) (lf 12684861589)) (node (lf 7315365933) (lf 129757741613220) (lf 16912449608) (lf 7315365933)) (node (lf 103916399665325) (lf 1153054011597390000) (lf 103916399665325) (lf 103916399665325)))) (node (node (node (lf 1204357) (lf 106115691405471) (lf 141303419248833) (lf 1204357)) (node (lf 46732801122323) (lf 15906611405) (lf 11274616839) (lf 46732801122323)) (node (lf 123708011454621) (lf 123709890977997) (lf 105565196386356) (lf 123708011454621)) (node (lf 8855301943827497320592) (lf 130857723322538) (lf 125359358771296) (lf 8855301943827497320592))) (node (node (lf 188423) (lf 1153027620231053472) (lf 3162383) (lf 188423)) (node (lf 7896026205551489900678) (lf 1008921229322190992) (lf 11275477032) (lf 7896026205551489900678)) (node (lf 125905692598437) (lf 6510338135) (lf 119858981978166) (lf 125905692598437)) (node (lf 450613) (lf 139104127639781) (lf 450613) (lf 450613))) (node (node (lf 918828892453732484) (lf 1630279) (lf 3309867) (lf 918828892453732484)) (node (lf 120409073868947) (lf 121510330671253) (lf 16107044881) (lf 120409073868947)) (node (lf 96768365985928) (lf 7181475939) (lf 126456722931776) (lf 96768365985928)) (node (lf 855787295844155546) (lf 132507192058063) (lf 855787295844155546) (lf 855787295844155546))) (node (node (lf 927837191354318982) (lf 129207314800843) (lf 3219847) (lf 927837191354318982)) (node (lf 1302559) (lf 122060556427466) (lf 98967321215016) (lf 1302559)) (node (lf 15906218149) (lf 843877) (lf 125358553464916) (lf 15906218149)) (node (lf 139100906021021) (lf 1892567) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 1335431) (lf 105015911309471) (lf 3187075) (lf 1335431)) (node (lf 117108257235091) (lf 14966989007) (lf 12885426183) (lf 117108257235091)) (node (lf 2885984291) (lf 139103053766861) (lf 119858847760436) (lf 2885984291)) (node (lf 1482805) (lf 68727060930667) (lf 138553498501216) (lf 1482805))) (node (node (lf 1368199) (lf 13356277955) (lf 3227925) (lf 1368199)) (node (lf 720660063086346376) (lf 5704933395) (lf 12885426193) (lf 720660063086346376)) (node (lf 1368103) (lf 123710025195727) (lf 128655075131446) (lf 1368103)) (node (lf 532533) (lf 132507057823949) (lf 532533) (lf 532533))) (node (node (lf 253959) (lf 98531217785703672605851654) (lf 3227973) (lf 253959)) (node (lf 4093911069) (lf 1761367) (lf 102264782405656) (lf 4093911069)) (node (lf 129205167055019) (lf 6913024035) (lf 14227767368) (lf 129205167055019)) (node (lf 68723570860085) (lf 141303419363565) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 1187977) (lf 7315497035) (lf 12080685108) (lf 1187977)) (node (lf 10805829787) (lf 122060489179290) (lf 11274879016) (lf 10805829787)) (node (lf 12819243183) (lf 925797) (lf 119861129461846) (lf 12819243183)) (node (lf 139101174472877) (lf 8389492828) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 172037) (lf 1581121) (lf 3293443) (lf 172037)) (node (lf 99516339658901) (lf 16040845519) (lf 15301640199) (lf 99516339658901)) (node (lf 1351717) (lf 123709890928797) (lf 128654940913716) (lf 1351717)) (node (lf 103915996881045) (lf 68727060930661) (lf 138553766936676) (lf 103915996881045))) (node (node (lf 756683911430455428) (lf 97926681079912863791333380) (lf 3195163) (lf 756683911430455428)) (node (lf 10404368998033204142098) (lf 6107586627) (lf 14362001425) (lf 10404368998033204142098)) (node (lf 127005338443943) (lf 1008928926440472734) (lf 125356808634426) (lf 127005338443943)) (node (lf 532505) (lf 139104127590605) (lf 532505) (lf 532505))) (node (node (lf 1433745) (lf 4899528773) (lf 3178833) (lf 1433745)) (node (lf 10537361557) (lf 119311441764505) (lf 117657945423896) (lf 10537361557)) (node (lf 1417261) (lf 130307497435301) (lf 15301640264) (lf 1417261)) (node (lf 106115557187765) (lf 1153054011731837104) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 1204243) (lf 14027432139) (lf 15301640197) (lf 1204243)) (node (lf 12819095703) (lf 68725718605909) (lf 123156577386536) (lf 12819095703)) (node (lf 16040583343) (lf 925737) (lf 128657222615126) (lf 16040583343)) (node (lf 9298010295745849426076) (lf 140754468831452) (lf 9298010295745849426076) (lf 9298010295745849426076))))) (node (node (node (node (lf 286727) (lf 4228341791) (lf 141304224686305) (lf 286727)) (node (lf 10403094675) (lf 15906513101) (lf 16107217008) (lf 10403094675)) (node (lf 106113677910169) (lf 68725718556701) (lf 138549740404776) (lf 106113677910169)) (node (lf 106114751766697) (lf 495454789460115498) (lf 126458467762266) (lf 106114751766697))) (node (node (lf 1351813) (lf 869299194305052832) (lf 3260685) (lf 1351813)) (node (lf 84022336846697872777953286) (lf 132505178595533) (lf 16107233392) (lf 84022336846697872777953286)) (node (lf 125905692565667) (lf 8265136760400524181660) (lf 12214403126) (lf 125905692565667)) (node (lf 103366241058964) (lf 139104396091627) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 1417373) (lf 125908377247941) (lf 3227941) (lf 1417373)) (node (lf 120409073885339) (lf 50583239802900) (lf 15435874321) (lf 120409073885339)) (node (lf 96768366002340) (lf 9445746397716005191888) (lf 119859653066816) (lf 96768366002340)) (node (lf 270248416591036442) (lf 132507192090855) (lf 270248416591036442) (lf 270248416591036442))) (node (node (lf 1433759) (lf 12175256455500821782594) (lf 3285391) (lf 1433759)) (node (lf 14832345237) (lf 1794139) (lf 128653061865496) (lf 14832345237)) (node (lf 11611234469) (lf 129757741613220) (lf 117661971955796) (lf 11611234469)) (node (lf 103916399665309) (lf 811091) (lf 103916399665309) (lf 103916399665309)))) (node (node (node (lf 1335429) (lf 106115691372719) (lf 141304157438144) (lf 1335429)) (node (lf 46732801155093) (lf 5436465227) (lf 11275395112) (lf 46732801155093)) (node (lf 123708011454617) (lf 123709890977949) (lf 12080185396) (lf 123708011454617)) (node (lf 3959857203) (lf 1071986469458493610) (lf 126458870415456) (lf 3959857203))) (node (node (lf 581639) (lf 1153027620096835744) (lf 3211535) (lf 581639)) (node (lf 1253401) (lf 5839167571) (lf 12080783412) (lf 1253401)) (node (lf 125906229469349) (lf 6510338127) (lf 123157516910646) (lf 125906229469349)) (node (lf 532535) (lf 139104127639757) (lf 532535) (lf 532535))) (node (node (lf 253969) (lf 47833655337027) (lf 3350935) (lf 253969)) (node (lf 837756402579759250) (lf 120960776315076) (lf 92369177608216) (lf 837756402579759250)) (node (lf 58827026554915) (lf 6778806307) (lf 128655746220096) (lf 58827026554915)) (node (lf 103366643761306) (lf 132507192058031) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 139273) (lf 129207314768067) (lf 139269) (lf 139273)) (node (lf 2214846487) (lf 999920078253801626) (lf 100066832859176) (lf 2214846487)) (node (lf 15906349229) (lf 925799) (lf 126458065109076) (lf 15906349229)) (node (lf 106115557138605) (lf 1892535) (lf 106115557138605) (lf 106115557138605)))) (node (node (node (lf 1597575) (lf 864796144299262110) (lf 3219847) (lf 1597575)) (node (lf 99516339626131) (lf 16040730831) (lf 12886007872) (lf 99516339626131)) (node (lf 6644080675) (lf 139103053766813) (lf 123157382692916) (lf 6644080675)) (node (lf 3557187605) (lf 68726792478821) (lf 126459138850916) (lf 3557187605))) (node (node (lf 1630343) (lf 13624713411) (lf 3277077) (lf 1630343)) (node (lf 972865490711134356) (lf 6107619411) (lf 589841) (lf 972865490711134356)) (node (lf 100616656707747) (lf 123710025195679) (lf 131953610063926) (lf 100616656707747)) (node (lf 434217) (lf 132507057823917) (lf 434217) (lf 434217))) (node (node (lf 385055) (lf 127007486173379) (lf 3162439) (lf 385055)) (node (lf 6241361941) (lf 51682885648454) (lf 105563317338136) (lf 6241361941)) (node (lf 129205167022243) (lf 1876069) (lf 14362001480) (lf 129205167022243)) (node (lf 68723570860077) (lf 132507192107217) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 1319057) (lf 5436448837) (lf 12214902838) (lf 1319057)) (node (lf 12819112095) (lf 1810525) (lf 116559507521576) (lf 12819112095)) (node (lf 12819226795) (lf 827465) (lf 123159664394326) (lf 12819226795)) (node (lf 139101174472861) (lf 8389492796) (lf 139101174472861) (lf 139101174472861)))) (node (node (node (lf 303109) (lf 4362575905) (lf 3227913) (lf 303109)) (node (lf 117108525703317) (lf 1712209) (lf 15301927012) (lf 117108525703317)) (node (lf 55528894275619) (lf 139103322218701) (lf 131953475846196) (lf 55528894275619)) (node (lf 12617949348) (lf 68727060930605) (lf 131956831289446) (lf 12617949348))) (node (node (lf 237585) (lf 97926681115943859833552900) (lf 3244315) (lf 237585)) (node (lf 87421711769747) (lf 6107586579) (lf 14630469649) (lf 87421711769747)) (node (lf 127005875314855) (lf 1843297) (lf 126456320278586) (lf 127005875314855)) (node (lf 335897) (lf 139104127590573) (lf 335897) (lf 335897))) (node (node (lf 1695889) (lf 5436416071) (lf 3211601) (lf 1695889)) (node (lf 14832345243) (lf 123709622493337) (lf 119856968712216) (lf 14832345243)) (node (lf 3020251173) (lf 15839568068) (lf 15435874376) (lf 3020251173)) (node (lf 106115557187757) (lf 1085498367919390896) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 1543675923) (lf 13758980293) (lf 15301910628) (lf 1543675923)) (node (lf 14966579351) (lf 68725718605853) (lf 125355600674856) (lf 14966579351)) (node (lf 8781505959783715651750) (lf 598057) (lf 131955757547606) (lf 8781505959783715651750)) (node (lf 1564735) (lf 140754468831420) (lf 1564735) (lf 1564735))))) (node (node (node (node (lf 286739) (lf 106115691405495) (lf 141304224686273) (lf 286739)) (node (lf 84672462880915) (lf 14832738501) (lf 139271) (lf 84672462880915)) (node (lf 123708011454623) (lf 105180088500219139439820828) (lf 100067638165556) (lf 123708011454623)) (node (lf 132504104607917) (lf 130307900137643) (lf 131956025983066) (lf 132504104607917))) (node (node (lf 1613957) (lf 1153027620231151792) (lf 3293453) (lf 1613957)) (node (lf 100615582834835) (lf 132506252353743) (lf 10200743953) (lf 100615582834835)) (node (lf 125906229436579) (lf 6510338139) (lf 116560447045686) (lf 125906229436579)) (node (lf 279253416822489110) (lf 132507057873101) (lf 279253416822489110) (lf 279253416822489110))) (node (node (lf 1679517) (lf 954875284410613892) (lf 3309861) (lf 1679517)) (node (lf 102815008776339) (lf 46734747664404) (lf 15436226662) (lf 102815008776339)) (node (lf 92919873962120) (lf 9445746397716005126304) (lf 123158187999296) (lf 92919873962120)) (node (lf 104466222637226) (lf 132507192090831) (lf 104466222637226) (lf 104466222637226))) (node (node (lf 1695903) (lf 12175328513094859710530) (lf 3252619) (lf 1695903)) (node (lf 14832607389) (lf 51133398278171) (lf 131951596797976) (lf 14832607389)) (node (lf 15906218155) (lf 6913024071) (lf 119860995244116) (lf 15906218155)) (node (lf 139100906021045) (lf 679987) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 1597573) (lf 106115691372703) (lf 141303352131776) (lf 1597573)) (node (lf 83418980732527781374738436) (lf 5436465223) (lf 12080701492) (lf 83418980732527781374738436)) (node (lf 8264866511433774596240) (lf 121510733455565) (lf 116560312827956) (lf 8264866511433774596240)) (node (lf 3557187619) (lf 129758144315562) (lf 128657893703776) (lf 3557187619))) (node (node (lf 1122439) (lf 5033730115) (lf 3178773) (lf 1122439)) (node (lf 2214797335) (lf 6107603027) (lf 12214255633) (lf 2214797335)) (node (lf 125906229502117) (lf 6376087639) (lf 125356540198966) (lf 125906229502117)) (node (lf 450601) (lf 139104127639725) (lf 450601) (lf 450601))) (node (node (lf 385041) (lf 56630687899719) (lf 3178821) (lf 385041)) (node (lf 981886983952629915) (lf 120960776315028) (lf 98966247473176) (lf 981886983952629915)) (node (lf 10994736874783114616866) (lf 7181492323) (lf 131954281152576) (lf 10994736874783114616866)) (node (lf 104466155389082) (lf 131407411994799) (lf 104466155389082) (lf 104466155389082))) (node (node (lf 270353) (lf 981897982156300482) (lf 11274616837) (lf 270353)) (node (lf 4228128799) (lf 122060556427418) (lf 102265856147496) (lf 4228128799)) (node (lf 4228243499) (lf 843849) (lf 131955623329876) (lf 4228243499)) (node (lf 106115557138589) (lf 1761463) (lf 106115557138589) (lf 106115557138589)))) (node (node (node (lf 873787397950718084) (lf 864796144030826654) (lf 3227907) (lf 873787397950718084)) (node (lf 117108525670547) (lf 14966972619) (lf 14227767303) (lf 117108525670547)) (node (lf 6644129827) (lf 123709890928845) (lf 125356405981236) (lf 6644129827)) (node (lf 4094074901) (lf 68726792478797) (lf 128658162139236) (lf 4094074901))) (node (node (lf 79790579942186610048679940) (lf 111063963566275) (lf 3211543) (lf 79790579942186610048679940)) (node (lf 972865490711117960) (lf 5839151171) (lf 1187912) (lf 972865490711117960)) (node (lf 127004935774371) (lf 122610245099727) (lf 138550679928886) (lf 127004935774371)) (node (lf 434201) (lf 139104396091597) (lf 434201) (lf 434201))) (node (node (lf 9961593105864873607174) (lf 127008023044291) (lf 3162443) (lf 9961593105864873607174)) (node (lf 6241624093) (lf 51682885648406) (lf 10201137176) (lf 6241624093)) (node (lf 837765199746654370) (lf 59930162520101) (lf 14630469704) (lf 837765199746654370)) (node (lf 68723570810925) (lf 141303419347121) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 1450129) (lf 6241755205) (lf 12885991488) (lf 1450129)) (node (lf 12819095707) (lf 53332555817045) (lf 117659019165736) (lf 12819095707)) (node (lf 16040452267) (lf 827433) (lf 125358687682646) (lf 16040452267)) (node (lf 139100905971885) (lf 8389361724) (lf 139100905971885) (lf 139100905971885)))) (node (node (node (lf 565253) (lf 106115691421857) (lf 3178765) (lf 565253)) (node (lf 117110136316053) (lf 53331750412361) (lf 15436144742) (lf 117110136316053)) (node (lf 88255274378863047984037892) (lf 139103322218653) (lf 138550545711156) (lf 88255274378863047984037892)) (node (lf 12617949332) (lf 68726792429613) (lf 138553901154406) (lf 12617949332))) (node (node (lf 368657) (lf 117111747289283) (lf 3277083) (lf 368657)) (node (lf 120407194837147) (lf 1744981) (lf 15033171985) (lf 120407194837147)) (node (lf 1384489) (lf 53332622934096) (lf 12885491776) (lf 1384489)) (node (lf 1531963) (lf 8855504637150434525356) (lf 1531963) (lf 1531963))) (node (node (lf 1302663) (lf 5436416069) (lf 3277149) (lf 1302663)) (node (lf 12684894365) (lf 123159866687700) (lf 123155503644696) (lf 12684894365)) (node (lf 7315234859) (lf 15839568036) (lf 15704342600) (lf 7315234859)) (node (lf 106115557187741) (lf 9445818464107209818288) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 1812111379) (lf 15906480331) (lf 15435874309) (lf 1812111379)) (node (lf 14966841503) (lf 68725987057749) (lf 126455112319016) (lf 14966841503)) (node (lf 106114751783081) (lf 1925227) (lf 138552827412566) (lf 106114751783081)) (node (lf 4362592315) (lf 140754468700348) (lf 4362592315) (lf 4362592315))))) (node (node (node (node (lf 9518817198302440767492) (lf 106115691405487) (lf 141304224555201) (lf 9518817198302440767492)) (node (lf 1220629) (lf 15906480325) (lf 10200743943) (lf 1220629)) (node (lf 106113677893785) (lf 123709890978005) (lf 102266661453876) (lf 106113677893785)) (node (lf 132504104607913) (lf 130857723322570) (lf 138553095848026) (lf 132504104607913))) (node (node (lf 73735) (lf 1153027620231151776) (lf 3326221) (lf 73735)) (node (lf 100615985488019) (lf 132506252353741) (lf 11274616849) (lf 100615985488019)) (node (lf 99517413531813) (lf 53332690001999) (lf 117659958689846) (lf 99517413531813)) (node (lf 104465886920854) (lf 132507057873069) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 1679533) (lf 1026937276964839556) (lf 3244331) (lf 1679533)) (node (lf 120409073901723) (lf 121510599237829) (lf 15704342545) (lf 120409073901723)) (node (lf 96768366002312) (lf 9445746396616225063072) (lf 125357211287616) (lf 96768366002312)) (node (lf 104466222637210) (lf 132507192090799) (lf 104466222637210) (lf 104466222637210))) (node (node (lf 1695919) (lf 129207314784459) (lf 3187075) (lf 1695919)) (node (lf 8117414157133615939732) (lf 423388948615282762) (lf 138548666662936) (lf 8117414157133615939732)) (node (lf 12685025453) (lf 130857387475110) (lf 123159530176596) (lf 12685025453)) (node (lf 139100906021037) (lf 6577340466) (lf 139100906021037) (lf 139100906021037)))) (node (node (node (lf 1204359) (lf 105015911309487) (lf 3162371) (lf 1204359)) (node (lf 99516071190675) (lf 14027448523) (lf 12214919222) (lf 99516071190675)) (node (lf 8265006124671624773776) (lf 121510733455517) (lf 117659824472116) (lf 8265006124671624773776)) (node (lf 3959873587) (lf 1941613) (lf 131956428636256) (lf 3959873587))) (node (node (lf 1237127) (lf 6644359235) (lf 3195157) (lf 1237127)) (node (lf 119307280507017) (lf 5704933443) (lf 12215001142) (lf 119307280507017)) (node (lf 8412526040113556504708) (lf 6376054863) (lf 126456051843126) (lf 8412526040113556504708)) (node (lf 450585) (lf 139104396091621) (lf 450585) (lf 450585))) (node (node (lf 647185) (lf 56630687948871) (lf 3195205) (lf 647185)) (node (lf 6241361947) (lf 120960574849172) (lf 100065759117336) (lf 6241361947)) (node (lf 129205167038635) (lf 6913024067) (lf 138551351017536) (lf 129205167038635)) (node (lf 1548349) (lf 1974385) (lf 1548349) (lf 1548349))) (node (node (lf 663569) (lf 1053955576194228418) (lf 11275378728) (lf 663569)) (node (lf 4228112411) (lf 120960977551514) (lf 105564391079976) (lf 4228112411)) (node (lf 11879702699) (lf 843817) (lf 138552693194836) (lf 11879702699)) (node (lf 139101174472885) (lf 2072701) (lf 139101174472885) (lf 139101174472885)))) (node (node (node (lf 73733) (lf 860289795624386718) (lf 3260675) (lf 73733)) (node (lf 117110136283283) (lf 14966972615) (lf 15033171975) (lf 117110136283283)) (node (lf 11476967587) (lf 139103322218709) (lf 126455917625396) (lf 11476967587)) (node (lf 270245118056103956) (lf 68726792478765) (lf 131956697071716) (lf 270245118056103956))) (node (node (lf 684626317392527492) (lf 1613893) (lf 3162395) (lf 684626317392527492)) (node (lf 1269787) (lf 5839151123) (lf 14227767313) (lf 1269787)) (node (lf 100617059377319) (lf 122610245099679) (lf 12482838586) (lf 100617059377319)) (node (lf 532521) (lf 139104396091565) (lf 532521) (lf 532521))) (node (node (lf 1302673) (lf 44535120453701) (lf 3342667) (lf 1302673)) (node (lf 10805813403) (lf 51682885550102) (lf 116558433779736) (lf 10805813403)) (node (lf 1053937981860438178) (lf 7315693605) (lf 15033172040) (lf 1053937981860438178)) (node (lf 68723570810909) (lf 1153054011731837136) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 1712273) (lf 7315628109) (lf 14227767301) (lf 1712273)) (node (lf 14966579355) (lf 68725987057755) (lf 119858042454056) (lf 14966579355)) (node (lf 12819226791) (lf 925769) (lf 126458199326806) (lf 12819226791)) (node (lf 139100905971869) (lf 141304224522429) (lf 139100905971869) (lf 139100905971869)))) (node (node (node (lf 1122437) (lf 141300197744801) (lf 3195149) (lf 1122437)) (node (lf 117110136348821) (lf 53331750395977) (lf 15704342535) (lf 117110136348821)) (node (lf 99517145063587) (lf 139103053717709) (lf 102266795671606) (lf 99517145063587)) (node (lf 12148048020) (lf 110016382146554406048989228) (lf 131957099724906) (lf 12148048020))) (node (node (lf 630801) (lf 125907840311491) (lf 3211553) (lf 630801)) (node (lf 102814874558611) (lf 51132995624981) (lf 15301640209) (lf 102814874558611)) (node (lf 92919941079177) (lf 53332622934048) (lf 116561118134336) (lf 92919941079177)) (node (lf 279256166205636650) (lf 7449960527) (lf 279256166205636650) (lf 279256166205636650))) (node (node (lf 1433735) (lf 360328107062231048) (lf 3318163) (lf 1433735)) (node (lf 14832378013) (lf 119311374647448) (lf 125354526933016) (lf 14832378013)) (node (lf 7315234853) (lf 15369535652) (lf 16107044936) (lf 7315234853)) (node (lf 139101174472891) (lf 1153054011731607728) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 5570207763) (lf 14027432133) (lf 15436128358) (lf 5570207763)) (node (lf 1318945) (lf 68725987057741) (lf 128654135607336) (lf 1318945)) (node (lf 132503030849705) (lf 59930565173291) (lf 123159932829786) (lf 132503030849705)) (node (lf 4228341815) (lf 139104060407996) (lf 4228341815) (lf 4228341815))))))
set_option maxRecDepth 524288 in
private def p2437947 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x92e1258256851b0b641664115822a10aa12bc2b505a507c61f5854880f7105c174402984ae10d40d9802903e213ca014c07b086a0fbc2058219057a06cc23684a7035206d40e8818b0bde180c1f982ff0052074c0e0828d037d00a615e8028886b113403d81b3036213bc2028452882f03dc17744138a421014299435787da15ea0e9c1d307e605740df432d840608042d5407b80f60cb2182c4ab001e004c0088422856711040758100853f0bf42b2407b80f6095a08ec3050692117203dc2b3031604740e8807b0366129c23685ef0c060fcc0e081bf05fe0574146c415083610840da815d053e02340cb811105190a7e002807d032e0a361ab80a280f70acc08e81b300f507fe17f829e80f706d40ff81fd0053080410184eb051a122423684a7031607442f7860307e60bfc1f684f50052105c209815f00f50c9e23d84fc851b0ca41f684f480f7065c046807b056e0b52014c435087e16ac0808341064e0a3415b802905ad0a7614e834088570dfc0a6440f84f201da197c24105950ace159811c858b0cbc16942b3836613e40f8c2fd0bdd0476159811d03e108be1fe83fb077610aa0f8c51d09d20dd425584710a2a07c4234411d889a0acc0d984a908de11a40f884fb023a0dc4280402b85560b4c015822e8063004c0078030852b0a5413742b1846e0b12157c2af0562103a15dc2bb054111d61bd855885670acc196847508ff0dbc23dc36d09e10a7e14f833c88eb0fa40d984fc88e7178c03b422f855608bc1f3436585560b4a159c2b3065b13a41bd850a85670acc0d984f485670cb415983e303660b4c232836507d613f2229c50106ee13c2226c1b30a050ace15981b309ed0ace0c582b307cd095e0d984f8847301bc0368340845f0b4c19e822f051a0b0c160808904ae09cc00e844d08a6103c1a8823888d311a40db81b109d111a627781b30a11119623281ad03661412232c4e9035213aa196c4650afe0cb42b94465864a0ca42b84463813e07b40ce445f88be13ac0dd84ce88bf06bc0d684ca889714c41c9852c8887054c1d38388815303ec05443918722167c1c9859680c7018c19c4021804600840cf403780e200da1c8c39107321652218c4070bb500562418014885f11d4225442788e6110a211c4710861043623f842e80d711ec213406988de108a016c01f005900e6011810c806f007c01c4027803e00da00bc06b004e005a009c01300d100460088068801f003c034401589460052225c4930029110e24780148863123400a442f893a0052213c49b0029108e245801480bf017c00a405d80ba0052019c033002900c60188014805b00b400a406180c20052017c02f002901062258040800f117c003434988c60d22154c46305510a8623282a088431194221441b88ca10c220cc4650835105e234842e8083109c0204415884201021a4c4230081001e20c80068553105c00342a1882a001a128c36b06da157a11dc3490b5d047620285dc820301b4080408d80320232051c01b023900a601480a2847300ac128401d803a08e201ac01d0475005e00b8034825f01bc150410d82c604ba01cc02d007101de03b82a8814300840504037805a00da039c073021902a601780a8848b0094122418980ea0622087c073021d091e012824681af01cc06b426f84f609ba214c40508510d0e1a2834302160b7a307c3a307f510a60ef842904551836083822a8c170a6414883de85270f6414983e088b71544233845b0a491826194834088b70dcc2b481a908b5181e094835c8b830a9c1a2442987f617041fe43a7874a0e9c024405588520152302c29b0681180e18081d707e91096020845f084918061c883f28acb0bdc2b2428387b20a0c1ef445b8bfa1432228c46508a1113e22d8469089d04be08b812e8bff0bdc1f845fd8256173a06bc0f101ae0432233c3eb08cd17260e783f288cf15ac1b6855087670ecc2e4445388ce114a2fdc321063e01222fcc31b063a0122193c32706820a3416945f782420d720bbc03102ed10a6233842884df08cc13745f587ca0b0a2f9c12b06bd17c604e80b48bdf07441fa45ed825605222f5c2ab049917a60e783f48bcf0aac160441f86520cf220ec2ab05850e0e15a840e87030e4c1f94271883e0152131c383070209c41314411883a0102207c411081d093612682d28b7310142f385b3076a16e22f3c3fd07f60c842e145c5854e17122f2c13b028d16ce0f985b28bc70a0c13f835a8bb7176c2f0c31b07720fe22edc5bb07f20fec18e85b283e307c41dc83bb0bb5177e1af847a8bbb07c41db83b50bb710ac02485d983e60ff20f8c3f907f607c4215c3130855175e0f7819c8b83037c14485c08bab061c11245d382560d722e8c12b07420d722e7c1d9033517360c382228b9707440e045c9876201222e3c1ef07f917161d883e08b870ed42e0417782ee01a22e0c3b7009110de2338436842b03f410a443988d210e22dfc187045116f611e82ca8b770eec02445b9863e0fe22dbc187045516d60c381468b6707c402445b185ee0fd22d7c2ad07cd11661af835d050e0ecc0244455810e0b0a215c3110091107e21584138082104c20f440f881e001a1d6c45508ce11621d5c3ad075601222d6c1d9038d16ae21580548b5306c429045a78a4216960db84ea8b47168429081b10a0916860d481ab0a11) (ReplayFast.packedGroup 6 0x1206081822288070dcc1ba84f08117022c0cb42718902127c263827087a711e424c84bf04e10e860bf8137028d05ce0b981ca848f0a1c12341e3808604b41af41e183c2078c0ce812d0132012218ec40903020e841e383d8858b100c25483d305750a66203831d0bc20eaa127c24f0589060e16d86188283060c0a042338316168210fc21f053106260c8850882d708cc0c4405782d6015a30fc3a906b9176e1d085da8c3701f40a640d987520d6c06c835c888704b41ae4383856e0e0a1c6c125088505d6142835a81b30914050c17502aa0e32041c08301b2028222ac3e508aa06721dcc28905020f82117c22f07720022298c0110a6101ae007806a887f10fc27a43b98772186a30ec2a703d5067e095819e80d70044009806a801709ac00544d18a0e06d4268461b86220fe230cc09b060d185e20284010456041c1e8417382e6071a0a0c127028118562a983290aad184e0c3840903d60892308c4090b6d17ee20481050b6d0c0e00483fe83af075c18145f986ee14f2265c1b70372132a2efc3290a810296052802e8bbb02640d145bb8a1606a4291450d8a1a06a429244d586da13520edc1d10b7505960ed81648aa3154417e855686170bcc1fa430986120c2a2edc269078a0e1a2e5c52b05fa14922d3c5a7035606b4277400b80f6002c0ba8012868710241a145c383b211b22d7c5470726152a031c06700c5032e03280ca8acb16bc2ce425784ae15922ddc18b037d16e629d81fd0a9116ce29583290a4d0f0604d83c0801709a40054573837e03bc05c414d838607040b6814c847308e425e45638ae60bf42b145af85fa162a0bac38702ea0e32267c1a9036a133a2d5c5330352146a2d4c127033516860e881c281ef03dc06545398a7207f42a345158a5a06a428a445381f2114a185c30b0091167e2b782ab0af9039607180e5034115c6032857081eb03e407a808500b915fe0f5819c82e305e40b8457180ce085a2b3c52d035e137a122c27b046609122b2c4ed0366141a298c00f002914262d085a88197020c06544e982f205cc1c440cb81b2032a262c18b0b9513062b682ab0af50efe1df8568896b15f41948590895712ac2ba44af8b160ca42bb44ab865216221dfc2fd0b1107e613f8244808f011402381f8863b101c18e83be868f10241a344a983ea0edc1fd448d80920f760f583fc84ab0b64246403384aa00ca0b8c17107b9128e21084148917038c05044598092090c16543c185b60c6416641c58666128a0b2c165038901561e0805487fb02640ce41eb83da07ac02443bd877a134c0d584ce877b06e40d7852082d307bc0cd83fb0b8e05a414483bc85770ff41fc83b5001107a60ee81db0091079e0f481e70091015e02b82ba83c7015c0f1444380ae122a004c057001110ae02b842a845f015c117443180ae110a008c0570021003e02b800e8027015c009442980ae10a2211c05708b10ece02b83b287a7015c21843a780ae0e9a1e8c05708450f3602b83d2877f015c1e643ab80ae0efa1afc0570755009e02b80268093015c024426d80ae09b2070c0570256174c1af828701c1078602b81e080430f44010431980ae0c5418c80488947015c1338049061602f4176440f835e1412147c28f081d0a5e14b817688a7015c0078452853f0a7c2b382f90afd00c602b8030886b04f421a4029832200a2228c3b108a104560ae811482ab045c0aa410d80ae00440078013021910be02b8011001e004c217417780ae05da018c011006112760ef83fc89370c9417b833c86cb02740cf432b83a20fca14ec12b0335054e0f283fe80eb0274167407182a60e2202dc32906c90166195829c80af12d403a807100b2015c02d836d06e60dec26284c1095217940a484af025606a4182430386060fd2249c4050b8d123e17c83f0891b02741664489830e0f62070c19f0336038424441e3833607860f081e30091122e0cf819b06ba0d7c0708287091305ac02444838b360ddc2ad447183ba030c07342bb8512039402442b985720aea230c2cf06b2068222ec405030e0f821cfc04108c20e7a004c00908b9114e004845288570024215422f801208ba018c0090061110e004844280bf002402f405d80120172017c009005d01860048060806700240194429801210a222cc0090bf50ece00483b2886300242fc43a780120e9a211c0090b850f4e00485b8879b002421843bf801216ca1d5c00908b10126004804884db00241d5418984f609b20b3c16703110bfe1bc837100d204ac035415582c6055214cc1ef01be0ff2039c0df00e5008e1e6848280430f4c1a2401f854a0f5a006c325067d002e1748299070d0026006800b0012007c03481b308e1007e006800b00120084217801f00460052010c00b0012003401081b10845073617c83f482a305440e641d58842028a02ac3bf00a900960ea82fe8047009401183710bbd11c6010847082f704e40be817a890705441c4401f803e008c23dc187029111be17e83f488db02740ce445d83ea07dc024434b83aa0e741f9418d869606341f344538022004c017445184860d6a1a3c2a7068d056e088815b0299044e08980a2889b0dec2af443f855613ca183c30705990c7618e83fc886b06cc229442b877216ea20bc31705990e6e1f68520806b00d4228841485ff0e6c1f94257805213a41bd80290a15)) (q (ReplayFast.packedGroup 6 0xfa089c1d107ea0cac13b80250c0200ec0c58197036a00640698349084a10f4219844901a20afc04483e7007e03c61008203022a188201fc1db098a00fc08a409783a20f3c1fa832b04ee0094300803b0316073417d8477092a0d2421284150866112421a804d032e013e0da80d0809b07441fa82fb065609dc01d818b009a013a037c15b03b501b60e8818b038208cc0b6815a809f012c1f3404d85ca0ae408882328097057c25180aa807f014c05c403d814602ac1cc84a10b4215ea01dc03f00760134027803d009601b41e98373096501b607884b703a2062c19583f5071e0bcc04b84bd02020b34036806f036a129416c860909710406043819702320d7204bc1d102020fd4179832b071e03c425b84bb036a129416d818f0306025c183410186560e3c2f782f7097a04042648377096504060d981a9036206d425384ad096212940c3840902d20a4c10540f18bde03c415584b907da06a425640f18316074417c832b071e0f9c0788089032e04641aa84bf05620d8a078c18b07ce0cac026804b007603c421d84470172045411940f183160f9c242846b035212b408082a106a203c2080c34f01e30fac26140ab86aa044a03ac0ab00e903b609d814281d70f0c1c4409381260212074c55f06da0fac2cd40d1811a001430d40ad815a02ae21181f5015502b6056842b013e07dc23040ad81a2027426980ad06c204ac0dd84ee81a30b3c056c243060502ae211812d0342108c096832108560b241b0404185f6105201ac17908a5007e082800e802f083405580170b5e0fbc01a4017841a005c1f58373008202b200bc38f0722007c00b80ad87d20c6200bc017041901061bd84fb07de03c41c8838f035614542d78017030e17ec20480408157131c241401f881201ac00f806b001e06041ec4059823e017a02ac28100ed010630e83e0802f0fbc1b984c70b26005c01ac1ab07d603c200bc30906e611e4056830105a208e42ca839508320e5c12582fd006a0fbc263859309320bdc13b822f027a0e441c78547030e03440558017008203a403583db05360d0412f80ed01d6092416a836707ca04c409d81a501e101061cb83490882010422b841104960154080834100b2096c13882d307c60e0c0a5826281a3009c2f28566815b0b44184837307ea08e40ff833d067e096c23c81610436034416b8349015a0aca184c31b0b1109c61848595073a09c2184c39707260f4a168c2d106520c6c255422f861208bc1bd820c86370e4c2c643198af20e4c2ba420d8aba0e4c2ac420b8416083400743098ac20dcc2cc42c3881207ac113822502120614024428f830e12241ed8409051d0a7e08584090b7d07b614f82c282d3042c114401d803a113c097412386be07b42ee409782d2048c048405d812e017205fc0bf00b902ee05d805c818b031402e409181220172047c08f00b90326064805c80f301e402e430589ae136c0e684e680f70c2403d40c18182017206fc44d0a01035606f85d281a3034406a833e85ff07dc0ce4073845608940798072853f021c0cf428786360eaa13ec583055a15aa053c4f109ea093427e4011855a0042042c08500b900be053802e84db042c204822a84a711941f5832684430f6c11083d6845f13fc1c984fa82cb0a2402b816484271034117420f880e1002049c09300b905be1dd844282d70f5c1ec82a502d605bc1c541c5878a0f1c007407b838a01ea0a8c0fd001d019e107815080cb019403382128333150429e85eb0a9105960e3816501b6012204ac09500b905a618c8458828f082400740df828e05a40f78187080a0f442db80df0c2d05a60f7819d028e0264215849e828f07bc0a381990bae066c049812b04da0f440b4419983de06740a380330916171a0a3c40507d603842b383710a6606bc272405f830e050a019c03300c20a1c2f982ff013a0664013847b093d00ce0ce819b012e047c019805d80ba017a019c061050e17cc236827d05120b2c0ce80970336047c11a8033004e051c129800f093e17ec170406188c607ac14f405f80c2017c00742ff833a15fc02b8287059d09e6022800907f904361e183a507b609e41c3406b87960f240074069875e174a00ac0150a8d00c604e82db082d00b6277837b0a7900561b9853c80270e3c247401185ea0b02007c0130022003c0168031002a10bc21381b703620434034830506d20514095806a802b004c008800f005a00c400a810d06d60dbc29885b500d100560098011001e00b4018844b00d216d40a2801505fe0c140d4832e8897004c008800f035a0cba213c0130022003c0d5832f87d6109a11dc4050c1d063e16d832e821f063c11d40f1889614d206ec0dd01e2043a14fc5a9009105f614f85870b220bd42b74141828201220a3c13902fa051a315c11f02660512314c51f0656141213ac3770b7500d613a80348a63004c2984627817205321cac395072e1052312c4ef0376134a311c0b90222070a293c5270352143a310c0b90385186607084f282c704ac1b1415782c6055a1bcc37706f213c224fc49f0b2e0dcc2af449f86e2127a094c35f025201222d2c1ab0b4917862c5836d0aad1336263855b09070dcc2c9425184a2120a207c4cf081e133213ac27504e60cf20b7c16f02a916861c183e68a1300dc058412382460d72263c36906da156224fc3770ab1) (ReplayFast.packedGroup 6 0xdcc291409786da142a04ac11702ad008604b80210a8606dc27b80e101450086050858307d6008428881a90a51008604a80210aaa009c1bd837309ee16040c385ec804315541bd837309ee00842c040a38146155205dc1ef047502e620485c100b902de0c385c48157081c0a34095812a1612029c5bd00a5006608582db003217c40f58611006d028e1b98580812f14440d48529012e02861b68554812f0fac2c1409586ee1552046c18704d9022e1c783b307e217fc314809b020e0bcc23885288113061c11285b7091203cc0354075848601d2040c0e100ff132c312406f854a0a9c204861303d616dc079810902ee0502020c04100fe15ac2ce8565036e13f4095806e8083162c03f856b0082160c13e82f5036e07b427e4041843206dc02084fc80ff013c0db84fc80fb02641af407b84460f541134079818a071a039c3b102e901be2f4819a80db038c17f405d8756083a02bc0fd052d014e02e82cc80a30f442008423030a01ca027c09d033d013604d80e6809704942e7404180d2084a01fc1e9044900f62ef85448077100c23a84fa805f005c1f84029811e0672012c0950176039a010c12b0245006e0f783fa80330c541a3400b83be12740b283fa800f0a7c010820a800b187c0b783a906b6028413d824508460c0a001c14f03950006000813d000a075c001400180020644234400583a200041fa832b071e00640c581bd027a000c18080cf05f6070411981b5031206c42a1811109a614fc248854505b60fb42a08007007a14e2001c001065607441fa82770032057c00d803b03160d24025843d07ce002c10181fd0922010400180050c45002e0e883f50032076c262811105ca000a000c00b0432006408c81d1031606441fa802500020c0406781b30382094c0fd8187010e022407685e080030cac0e883f504ee00640af801b0076062c1a48415084a10f42108449005e00a409e804b07ce00040208003000a04440df81c3040602e2001c0190656057c0e883f504ee00ec00d8425089210542108349087a062c0518381029a020405c805301de01ba000c00100a2000c24b80a30b620e04313402f8032006c19581d107ea09dc0af803b069210f420880250016062c0c8833b0812042c0d9804b07ce094c2df81fb03b61314088808105ca047405c8051055d009619581d107ea09dc00580190036009401d818b0322128421a8041005e00fc15e81d700960f9c2d583ed098100fe012858f0b0a12840c8832b03a20fd413b801902be0e3c00d803b031615b408e82db019e16ac11983570222001c2cb803d82020c1a003c15f00360e041aa814d07ce112415b82b5000d00be012843503220cac0e883f504ee00640af801b0076062c301841508221084017811b007a0fb42d5402f871e04641ae85968017009400581b509c9002e0e8802f005204f4005803f0b62125c020403f836a136a005c32b071e006408c835d099e00bc195838f03a20fd41798017001600a40c382770032057c00d81190076062c0a1813300f206d424384dd09be180c08d8355082a0a841f382b507da1362017c03f036610240c884cf005e094a020c0190656057c0e883f504ee006c01d804d008100fe152840900320464195838f07ae0f141ae80168043042c010826c805f061c1058229020a003c01383a080430a9414983df0c16015c0104019831607440cb8019004a00ec19583f504ee034c01f835300fe00bc1a4839f087a10cc0da83e706fe06fc0e180ef00fa01b405c402f831607440cb83f501a60cac0ae81c300fa074c077802f05f202e421c808b05fa0af40fd839702b201fc01f804f00760fbc0c881b3036206a41298087011a1374271830509a6176c18e807b001d02360fd81bd011a0a7c248839b07d60cb42a0824f0b71023617e82bd07de125c1f5832d0aca0fb41278562810f06440d982530352025a017c18b03a2065c195815d038601f405b81d301de07ec1cb803f07ea034c1c7804f010e0fbc0c881b3036206a40da8253011a10b421b80b905c616c401780978a56148414f84ce805f00bc26b853f053e05f2044c40902d100be0de835d06b604841208085014a00bc26e84e309a60714204816a80ff062c0e8819707ea034c195803b057e01fc044815d03a6070c07782e5017210ec20d8096811301fc15f80d304ee00641a48433012d00fe0c581d1032e0fd40698019007e0afc03f8089012f06d4046408983a20fd419582770076062c2168433086e0d240ae81d30386080c17280b8807f06d40c583e70656005c1be81d1032e0fd406982770032009401d8191007e12641cf851502ba074c1f581c30b2601f41a8834f0552001c21e8433089203c4036c1cd011900fe0e883f501a60cac13b80190076062c1a5818d0692109421e8433089203440a682f9007d013e01281a90a6603a4012c03b03a2062c19583f50c02009413b8097057a022417d806d032e00641a4842508661124027406d811207441e78601004a0fd4195827700760bec00d8425089201b4172844503160f9c21a80aa812f025c044c3cf06560e6401281d10c020fd408984350112033c119806d02220754223408980360cac1cc81d107ea09dc01286010076062c1a48425009610f4222844907ce028c0368081022215ca01fc1d703a20fd4195818b057e02241f380b901de))) (q (q (ReplayFast.packedGroup 6 0x1941f680d100be01941f58047009e00f40cc404f80ca005402f83eb009e01141d78047001206dc03880750ba610fa03ac05d07ce04c405383af033e058c06580f680e312bc1b68614809f011400a83af009e054c08a81e100fd019600a80d1008a0ebc2e985a680bf017c004846680bf002429f81ab0a49007615682c105ce0cf4116826104ba007200ac4cd002a01941f5805e80cb0fac1b981ab0a45018e2b483690ad5017e0d5852c8073011c01c405d857612a4089405b822a0542026c3eb00190116071849f008a0344040804d04f210aa022c045093d01560f283fa808f03441628046809f079414e404d86ee037c0d885d30a15011e24f804501be0ddc29e81b101c2142a022c54d01be06c4070851a807316241b98556804303b401080318072031c0e2400981a2011c1f68047008a01fc0188009063e009c170862b00a50116004831f006201140238365013a04cc2368255009a047c167827b047a029404280dd016204fc0d380f500ca033419c8120809b002403a803a806300c4162807f009a04ac24f404d808e01fc02782c5004e01340a2813702cd013e162846d033601fc095804f037213941b884de809f15341b8854680130024236819d0336027c024812700fd01360138148808f011c00a81ab014214b2023c3bd015a013c2d24039818600e421880c880870a3c1c3403981de0e1a012c405043a15c410b840100aa05c2011c02300e20e1c08080ef01da02ac00781e900f100362dd815d00b6021c0d480250a0e00340268047039e1194021840f0b46061c02e80ab090201ac0078077027205ec01c805e80bb010c23285a3030e01341e483db05460a6c14780870352016c02e850f0a260094283800d0a3a056c20f849b02520bcc0a5405d87d2013202dc5a308ca103c02381cf011a0562012c5bb02ba01342d18087081e06a4232800d0a3a00942868047039e061c13685bb07d2144c17e850f00b609642f3402588ca06f4006804d008e073c021840f0b4605640ad818704da114409e835b025217dc083809b044615c403b80f9004a0b1c059400d8b4611942078043008e073c04381a904ea003428d404d810e06a40624047808e021c0d48043081e11942d1804d02b60b6c09e85f700ba024428e830b059901360238465010e06a4021840f0b4602bc28e83f505e6028c0ad813d0bee0244167828d012e16ec121851706ee181c28d804906ba041c060811d00420134031829503d2055407540af808e168c1e6815880bb0c5c16d82cb04860172023c1590a1a119404381a90086103c2d18187008e09b4289800d08de1472006c18704da144c202861704560bcc07f800d0275011e04381a90b46011c28e83ab0b461194021840f029a09fc2dd837306b61452023c50d010e06a4023846f0a25011e28680870352103c2d1812d0812042c05c851d039a0fd417981090156011c04381a90b4616ec204804308ca0db41b984890a2e1454035835b025202f4088824501cd010e021815a81170e3c2e440438b76033c28680870352103c23285a302ba0ecc04580430a25022e1d7851d0766026c0c3838f011617fc08c82cf059a0d64120805f029204d405780c1010901ee1d9810703ba01ea067c465010e06a420785a302b20e3c0c383af0a3a0fc417e851307e6073c136404380860f02062c5bb01170db428b4087811616ec0af80870a6a11940ad82750a66168c0c38505018a0584000836d0a3e14bc055820900d60fa41ed828f0a4e0a6c148841f09360bcc09040c5881e168c08180ff011616ec0af833b010e09d4299815b08ca05940628077801e01ac07480cf08a201da0b2c08b02be0cec23282750a66168c0c381650a5e0f241f483db0b6618120b2c36d0b75058629a81870a0a088c0e7833b07ea172c000851f08a207a2062c36d0a5d022e0af808702b609d4299840f0b460e3c19d8535011603120afc0870a6a11940ad82750a66168c0c38505081e14ac13680b703d2057a043c46502b609d429985a3030e1414207821908260ebc0a6829302c214ac043810b017209b20b0c33b08e505460768120817310241d581f303be0f4414382a70ae205c40a880b882bf000428f415d86ee16aa0adc5bb06e614520acc2750b55055e081806a829b10140c3845d076a0f441d5860c8297030c0104147832206cc12941438156071a05bc409016d042615281090689050611b835a81d30f2c09c817f06ce0f6c074835a827b09041ad4113822e044a041c0830129044e08a8048812b072c0b9809481e3044c078800e82770fec1fc81150755006e202801a81ef048407b802081970a5413780cb023904ce0f2846c82630bcc1fb845481bf0de406f412d881e0a7c2324125832206d4268800109cd048e1718322819b0b8c066402185de0082090c2e90041047617680208193032401040c18182008208dc30d004104661878020822f0c4c01040bd817a0082061c0c30041031e0638020822b0c440104113866e0082088c333004104261988020820309a401040f1866a0082077c26b004103b61338020803b09cc00e40878362021a074c23103f1038e2fc854c81a3168c07181b103e2034407140e785d60082071c50b0b460db41f5851681a70bc401040d183620db429e40cf87b60f5c0c0840a818b14d42e583f08147147417b85128143) (ReplayFast.packedGroup 5 0x2006c0e10001001e23f855b06f613f2001c03d037200e2000c00d07d6094402680550002051c06880070812061c0068011016e000c102803e800f10240c380070019000602a81b500be13341a9814700ba0344006804f028e000422d85e1001e011401680310036011c126400f801e0bf4028847d0aee12bc015405185fa0fd40ca841d06da154a027c04f00030004028405f89aa138202ec3ed0019016e00480d30202050a02ac0970a2d0146018836d00350006000853b06da14da027c20500f617dc09e80a5012202141ad80bf048604a2001c0030249011e001859e808b000c25a4041800614d201ec0030a9d00e600184e68063000c2ce402d800615f2012c0030b31008e0018502804300240e38173015603c408080d28037000c2b0400b871e002c00b401180720032007c2fd032617d2005c3c30045002606183a70061001600183730ac1000e001800505320092002c003000a0f340074005801e00840048005075e002c27c84f302820042005c00b035a0dec29140058006002c00d800f000a02ec0108009005a13ec27f84eb09e6043c276402d835a00b2002c00301761014002402d86ea14b200dc00d0017003c00d800a804b002401d401b804a000c202805d0926006c03682890245009600181ef080a11b423180508017000c0078405004a0814005402584ae002601280090006003c01283af08ba061c01640258072003c01282c5001900960078039001a000c0c3840503de16dc2ea821f085203cc1e8802480730fac266402d800610141d7829308e50086001840502760edc1e881130bb1007608380990169003e06f801d001e127a00ec00d07d60942007c25101aa000a004c2990005001615d81e500aa0f4407280db0129000e0688065008a00741d180030012151c002835b0102054c14281e080130da40f84003836e0194001801d06fa01141e780470012003c01084f90ba200e2010c2ad064a0bd419e801104e60974173822d051609941d6812e801f13cc2e883eb00c5000e022801d002a000c007800501a1000e004801d002a0364022801d0746008400e8045074600c4001802d09d20852016c1e70392053c01683fe80070e8c01881e7000600f2007c3a30062003c010c1150041003e03381e7038e072c108814f001e01240808117029500f602d811d005b045c024401d807a011400a83cf0012010402780d1003a0384016401d86a606dc00e80e109fd007617a83250039013e02380150a8a03440db80e109f1010629f80d1036e186201ec015008a00f42a581b10a3201a40db84fe807b019401e834d002a011c1f585490362145c0208080807b)) (q (ReplayFast.packedGroup 4 0x4600081d90041003e00780df0002003c070849e801f0004022800f0b4e0ef401e8011001e0052008c5d302560102007c001008a010c012801108be005c00c810b003a003c1c6801f079201ac01482a7076201cc1ad8343047e03ec04785088053000408582c3009200d404c8508803f102400f82a707620f5a00fc001001e123200ec0110075005e0008011008a117c01b8043004a005c16e801d0076003c1c683b300920d6c2f1823f011e00a405a81570441005e018803a8023000401280450086061c0088409002e009c03783df07c201ac00f80330512041416f8346802f0004204818700320a7c04681eb054e0a0c1dc806b01fa0d0a008c043001a011c0128045000a014401c82e1002200fc17e802f07e20e3c01540118002003400880170bfe015408d805280ab018400040518086014402a800d000a00b401740558002061c015810d07ba0e9a028c043001a0014008801700021724236404f81260002026c3c905460f6a012c3e9008500160028024808f000409a8058808b0fac021404180fa022c0d1403d807a06ac0204043800e0034266401f800207ac30986110ae205e400f403f8a4a06bc26b40398a5606bc26e4031800211440f5800f0092027c0ce402d877e0dcc2a8402b8786010a008c001078600cc021400f83c6) (q (ReplayFast.packedGroup 3 0xbc00980428003005c003800f0086009c2da804707d6002c00880090056016c00081cb074e091c1c280a900ae08d40274017801e002c00380190106005a00fc01f000e010c1f583bc803f010c007800b000e01540c3801f009a02240558409038e035c2e640018b5a000200fc033000100762fe80008033173c0004017833a0002005c1d90001001e00b800d0016001c1f585a6802f0054005c0170002003c0ec800b053a037a00bc0010016003c0ec81e1033a012c047823f07620d6a005c49f00760014000800f03b202342e1845b005a1334005802f0027004c015400b8002003c0ec85c3011a1334016800b07e1) (ReplayFast.packedGroup 1 0x38001000600040078005003a008c1bd801a800b0014000c0070002011422f4001801a127c0068015003e003c22d800105f2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437947 : (runProg 5 (evenMask 217) (s2437947,get4 s2437947 0) p2437947).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  intro h44 h58 h59 h60 h61 h63 h64 h100 h122 h123 h127 h191
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u60 Z3052 60)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u181 := (R Z3803 u207 207)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have u52 := (R (R (R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60) u64 64) u188 188)
  have u28 := (R (R (R u60 (R (R (R Z3075 u44 44) u58 58) u59 59) 60) u64 64) u188 188)
  have u92 := (R u28 Z1375 28)
  have u116 := (R u52 Z2647 52)
  have good : Claims4 f s2437947 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z1549 63),(R Z3210 u122 122),(R u1 Z9 1)⟩,⟨(R u1 Z386 1),(R u70 Z1946 70),Z3929,(R u1 Z386 1)⟩,⟨Z760,Z2345,Z4044,Z760⟩,⟨Z1198,(R (R Z2722 u61 61) u181 181),Z4133,Z1198⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1628,Z3375,(R u70 (R u65 Z66 65) 70)⟩,⟨Z469,Z2034,Z3971,Z469⟩,⟨Z875,Z2374,Z4064,Z875⟩,⟨(R (R Z1320 u89 89) u122 122),Z2780,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1727,Z3472,(R u6 (R Z264 u5 5) 6)⟩,⟨Z613,(R (R (R Z2138 u44 44) u58 58) u170 170),Z4002,Z613⟩,⟨(R Z998 u92 92),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4092,(R Z998 u92 92)⟩,⟨(R (R Z1451 u61 61) u157 157),(R u63 Z2821 63),(R (R Z1451 u61 61) u157 157),(R (R Z1451 u61 61) u157 157)⟩⟩,⟨⟨(R u71 Z310 71),Z1866,Z3817,(R u71 Z310 71)⟩,⟨(R u70 Z676 70),(R (R Z2274 u100 100) u124 124),Z4026,(R u70 Z676 70)⟩,⟨(R u6 Z1077 6),(R (R Z2592 u113 113) u122 122),(R Z4111 u100 100),(R u6 Z1077 6)⟩,⟨Z1512,(R Z2911 u116 116),Z1512,Z1512⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1563,Z3310,(R u65 Z21 65)⟩,⟨Z431,(R u70 Z1951 70),Z3945,Z431⟩,⟨Z781,Z2357,Z4050,Z781⟩,⟨Z1213,(R (R Z2748 u113 113) u125 125),Z4140,Z1213⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1638 u92 92),Z3382,(R u7 (R u1 Z99 1) 7)⟩,⟨Z525,(R Z2059 u100 100),Z3982,Z525⟩,⟨Z884,(R u63 Z2388 63),Z4068,Z884⟩,⟨(R u60 (R u28 Z1379 28) 60),Z2784,(R u60 (R u28 Z1379 28) 60),(R u60 (R u28 Z1379 28) 60)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1746,Z3524,(R u70 (R Z280 u69 69) 70)⟩,⟨Z625,Z2161,Z4007,Z625⟩,⟨(R (R Z1003 u92 92) u116 116),(R u57 Z2493 57),Z4096,(R (R Z1003 u92 92) u116 116)⟩,⟨(R Z1478 u125 125),Z2838,(R Z1478 u125 125),(R Z1478 u125 125)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1892,Z3868,(R u71 (R Z314 u69 69) 71)⟩,⟨Z686,(R (R Z2323 u105 105) u125 125),Z4032,Z686⟩,⟨(R u70 Z1102 70),(R u60 (R u52 Z2649 52) 60),Z4116,(R u70 Z1102 70)⟩,⟨Z1517,(R u123 (R u121 Z3039 121) 123),Z1517,Z1517⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1572,Z3318,(R u65 Z26 65)⟩,⟨Z451,(R u71 Z1993 71),Z3953,Z451⟩,⟨(R u1 Z798 1),Z2363,Z4054,(R u1 Z798 1)⟩,⟨Z1269,Z2755,Z4145,Z1269⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u65 Z1670 65),Z3415,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z574 u92 92),(R u57 Z2074 57),Z3989,(R Z574 u92 92)⟩,⟨Z898,Z2410,Z4072,Z898⟩,⟨(R u60 (R u28 Z1388 28) 60),Z2791,(R u60 (R u28 Z1388 28) 60),(R u60 (R u28 Z1388 28) 60)⟩⟩,⟨⟨(R u7 Z292 7),Z1769,Z3635,(R u7 Z292 7)⟩,⟨(R u6 Z647 6),Z2170,Z4018,(R u6 Z647 6)⟩,⟨Z1045,(R u57 Z2503 57),(R Z4102 u100 100),Z1045⟩,⟨Z1488,Z2887,Z1488,Z1488⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u6 Z1915 6),Z3908,(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z714 71),(R (R Z2328 u105 105) u125 125),(R Z4036 u100 100),(R u71 Z714 71)⟩,⟨(R u71 Z1144 71),(R u60 (R u52 Z2658 52) 60),Z4123,(R u71 Z1144 71)⟩,⟨Z1522,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z1522,Z1522⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1587,Z3325,(R u6 (R u1 Z40 1) 6)⟩,⟨Z459,(R u71 Z2004 71),Z3965,Z459⟩,⟨Z845,Z2368,Z4058,Z845⟩,⟨Z1312,Z2764,Z4151,Z1312⟩⟩,⟨⟨(R Z190 u100 100),Z1716,Z3443,(R Z190 u100 100)⟩,⟨(R Z602 u5 5),(R u57 Z2081 57),Z3995,(R Z602 u5 5)⟩,⟨Z931,(R Z2433 u127 127),Z4083,Z931⟩,⟨(R u60 (R u28 Z1394 28) 60),Z2796,(R u60 (R u28 Z1394 28) 60),(R u60 (R u28 Z1394 28) 60)⟩⟩,⟨⟨(R u71 Z302 71),(R u52 Z1802 52),Z3689,(R u71 Z302 71)⟩,⟨(R u70 Z664 70),Z2253,Z4022,(R u70 Z664 70)⟩,⟨Z1057,Z2586,(R Z4106 u100 100),Z1057⟩,⟨Z1508,(R Z2907 u116 116),Z1508,Z1508⟩⟩,⟨⟨Z368,(R u70 Z1935 70),Z3925,Z368⟩,⟨(R u71 Z729 71),Z2335,Z4040,(R u71 Z729 71)⟩,⟨(R u71 Z1156 71),(R u60 (R u52 Z2665 52) 60),Z4127,(R u71 Z1156 71)⟩,⟨Z1532,(R (R Z3205 u122 122) u125 125),Z1532,Z1532⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u63 Z1550 63),Z3304,(R u1 Z10 1)⟩,⟨(R u65 Z399 65),(R u70 Z1947 70),Z3932,(R u65 Z399 65)⟩,⟨Z771,Z2348,Z4046,Z771⟩,⟨Z1200,(R (R Z2726 u61 61) u181 181),Z4134,Z1200⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R Z1634 u92 92),Z3376,(R u70 (R u65 Z67 65) 70)⟩,⟨Z495,Z2040,Z3972,Z495⟩,⟨Z878,Z2377,(R Z4065 u100 100),Z878⟩,⟨(R (R Z1321 u92 92) u122 122),Z2781,(R (R Z1321 u92 92) u122 122),(R (R Z1321 u92 92) u122 122)⟩⟩,⟨⟨(R u70 Z277 70),Z1736,Z3491,(R u70 Z277 70)⟩,⟨Z616,(R (R (R Z2140 u44 44) u58 58) u170 170),Z4003,Z616⟩,⟨(R (R Z999 u92 92) u116 116),Z2482,Z4093,(R (R Z999 u92 92) u116 116)⟩,⟨(R (R Z1453 u61 61) u157 157),Z2833,(R (R Z1453 u61 61) u157 157),(R (R Z1453 u61 61) u157 157)⟩⟩,⟨⟨(R u71 Z311 71),(R Z1874 u5 5),Z3823,(R u71 Z311 71)⟩,⟨(R u70 Z677 70),Z2276,Z4027,(R u70 Z677 70)⟩,⟨(R u70 Z1089 70),(R (R Z2593 u116 116) u122 122),Z4113,(R u70 Z1089 70)⟩,⟨Z1513,(R u57 Z2926 57),Z1513,Z1513⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1565,(R (R Z3313 u124 124) u127 127),(R u65 Z22 65)⟩,⟨Z437,(R u7 Z1962 7),Z3946,Z437⟩,⟨Z784,Z2359,(R Z4051 u100 100),Z784⟩,⟨(R u57 Z1223 57),(R Z2750 u125 125),Z4141,(R u57 Z1223 57)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1639 u92 92),Z3384,(R u7 (R u1 Z101 1) 7)⟩,⟨Z527,(R u57 Z2067 57),Z3984,Z527⟩,⟨Z886,(R u63 Z2390 63),Z4069,Z886⟩,⟨(R u60 (R u28 Z1382 28) 60),Z2787,(R u60 (R u28 Z1382 28) 60),(R u60 (R u28 Z1382 28) 60)⟩⟩,⟨⟨(R u7 Z285 7),Z1748,Z3613,(R u7 Z285 7)⟩,⟨(R Z627 u69 69),(R (R Z2164 u105 105) u122 122),Z4015,(R Z627 u69 69)⟩,⟨Z1017,(R u57 Z2497 57),Z4097,Z1017⟩,⟨(R (R Z1479 u89 89) u125 125),Z2839,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1895,Z3899,(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z691 7),(R Z2324 u105 105),Z4033,(R u7 Z691 7)⟩,⟨(R u70 Z1103 70),(R u60 (R u52 Z2652 52) 60),Z4117,(R u70 Z1103 70)⟩,⟨Z1518,(R u123 (R u121 Z3040 121) 123),Z1518,Z1518⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1584 u127 127),Z3320,(R u65 Z27 65)⟩,⟨Z453,(R u71 Z1994 71),Z3954,Z453⟩,⟨(R u1 Z802 1),Z2365,Z4055,(R u1 Z802 1)⟩,⟨(R u28 Z1272 28),Z2758,Z4147,(R u28 Z1272 28)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u65 Z1673 65),Z3417,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z576 u92 92),(R u57 Z2076 57),(R Z3991 u100 100),(R Z576 u92 92)⟩,⟨Z926,Z2412,Z4073,Z926⟩,⟨(R u60 (R u28 Z1390 28) 60),Z2792,(R u60 (R u28 Z1390 28) 60),(R u60 (R u28 Z1390 28) 60)⟩⟩,⟨⟨(R u7 Z295 7),Z1784,Z3642,(R u7 Z295 7)⟩,⟨(R u6 Z651 6),(R (R (R Z2191 u44 44) u59 59) u171 171),Z4019,(R u6 Z651 6)⟩,⟨Z1048,Z2541,(R Z4103 u100 100),Z1048⟩,⟨Z1490,Z2888,Z1490,Z1490⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u6 Z1918 6),Z3910,(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z720 71),Z2329,Z4037,(R u71 Z720 71)⟩,⟨(R u71 Z1150 71),(R u60 (R u52 Z2661 52) 60),Z4124,(R u71 Z1150 71)⟩,⟨Z1523,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z1523,Z1523⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u28 Z1599 28),Z3353,(R u6 (R u1 Z41 1) 6)⟩,⟨Z460,Z2011,Z3966,Z460⟩,⟨Z854,Z2369,Z4059,Z854⟩,⟨(R (R (R Z1317 u89 89) u92 92) u122 122),Z2768,Z4154,(R (R (R Z1317 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u6 Z255 6),Z1718,Z3445,(R u6 Z255 6)⟩,⟨Z607,(R u57 Z2083 57),Z3997,Z607⟩,⟨Z933,Z2435,Z4084,Z933⟩,⟨(R u60 (R u28 Z1395 28) 60),Z2797,(R u60 (R u28 Z1395 28) 60),(R u60 (R u28 Z1395 28) 60)⟩⟩,⟨⟨(R u71 Z303 71),(R u52 Z1805 52),Z3690,(R u71 Z303 71)⟩,⟨(R u70 Z668 70),Z2262,Z4023,(R u70 Z668 70)⟩,⟨(R u6 Z1063 6),(R (R (R Z2588 u113 113) u116 116) u122 122),(R Z4107 u100 100),(R u6 Z1063 6)⟩,⟨Z1509,(R Z2908 u116 116),Z1509,Z1509⟩⟩,⟨⟨(R u1 Z370 1),(R u70 Z1938 70),Z3926,(R u1 Z370 1)⟩,⟨(R u71 Z730 71),Z2339,Z4041,(R u71 Z730 71)⟩,⟨Z1158,(R u60 (R u52 Z2667 52) 60),Z4128,Z1158⟩,⟨Z1534,(R (R Z3206 u122 122) u125 125),Z1534,Z1534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1561,Z3305,(R u1 Z15 1)⟩,⟨(R (R Z417 u89 89) u105 105),(R u70 Z1949 70),Z3939,(R (R Z417 u89 89) u105 105)⟩,⟨Z775,Z2351,Z4048,Z775⟩,⟨Z1204,Z2736,Z4136,Z1204⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R Z1635 u92 92),Z3378,(R u70 (R u65 Z68 65) 70)⟩,⟨Z503,Z2045,Z3979,Z503⟩,⟨Z880,(R u63 Z2385 63),Z4066,Z880⟩,⟨(R (R Z1348 u59 59) u155 155),Z2782,(R (R Z1348 u59 59) u155 155),(R (R Z1348 u59 59) u155 155)⟩⟩,⟨⟨(R u70 Z278 70),(R Z1741 u100 100),Z3495,(R u70 Z278 70)⟩,⟨Z618,(R (R (R Z2141 u44 44) u58 58) u170 170),Z4004,Z618⟩,⟨(R (R Z1001 u92 92) u116 116),Z2485,Z4094,(R (R Z1001 u92 92) u116 116)⟩,⟨(R (R Z1476 u89 89) u125 125),Z2835,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩⟩,⟨⟨(R u71 Z312 71),(R Z1875 u5 5),Z3854,(R u71 Z312 71)⟩,⟨(R u70 Z679 70),Z2283,Z4028,(R u70 Z679 70)⟩,⟨(R u70 Z1093 70),(R u52 Z2597 52),Z4114,(R u70 Z1093 70)⟩,⟨Z1514,(R u57 Z2928 57),Z1514,Z1514⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1566,(R (R Z3315 u124 124) u127 127),(R u65 Z23 65)⟩,⟨Z443,(R u7 Z1965 7),Z3948,Z443⟩,⟨Z787,Z2360,Z4052,Z787⟩,⟨(R u57 Z1225 57),(R (R Z2751 u113 113) u125 125),Z4142,(R u57 Z1225 57)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u1 Z1647 1),Z3412,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z533 28),(R u57 Z2070 57),Z3985,(R u28 Z533 28)⟩,⟨Z889,(R u63 Z2394 63),Z4070,Z889⟩,⟨(R u60 (R u28 Z1384 28) 60),Z2788,(R u60 (R u28 Z1384 28) 60),(R u60 (R u28 Z1384 28) 60)⟩⟩,⟨⟨(R u7 Z286 7),Z1754,Z3632,(R u7 Z286 7)⟩,⟨(R Z630 u69 69),(R (R Z2166 u105 105) u122 122),Z4016,(R Z630 u69 69)⟩,⟨(R Z1027 u5 5),(R u57 Z2499 57),Z4098,(R Z1027 u5 5)⟩,⟨(R (R Z1480 u89 89) u125 125),Z2845,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z1900 u69 69),Z3905,(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z694 7),(R (R Z2325 u105 105) u125 125),Z4034,(R u7 Z694 7)⟩,⟨(R u7 Z1124 7),(R u60 (R u52 Z2655 52) 60),Z4119,(R u7 Z1124 7)⟩,⟨Z1519,(R u123 (R u121 Z3041 121) 123),Z1519,Z1519⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1585 u127 127),Z3321,(R (R u65 Z34 65) u69 69)⟩,⟨Z454,(R u71 Z1999 71),Z3957,Z454⟩,⟨(R u1 Z811 1),Z2366,Z4056,(R u1 Z811 1)⟩,⟨(R u28 Z1281 28),Z2761,Z4148,(R u28 Z1281 28)⟩⟩,⟨⟨Z162,(R (R Z1687 u105 105) u113 113),Z3424,Z162⟩,⟨(R Z579 u92 92),(R u57 Z2078 57),(R Z3992 u100 100),(R Z579 u92 92)⟩,⟨Z928,Z2419,Z4075,Z928⟩,⟨(R u60 (R u28 Z1391 28) 60),Z2793,(R u60 (R u28 Z1391 28) 60),(R u60 (R u28 Z1391 28) 60)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1786,Z3661,(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z653 6),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z4020 u100 100),(R u6 Z653 6)⟩,⟨(R Z1051 u69 69),Z2548,(R Z4104 u100 100),(R Z1051 u69 69)⟩,⟨Z1499,Z2900,Z1499,Z1499⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u6 Z1923 6),Z3914,(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z726 71),Z2330,Z4038,(R u71 Z726 71)⟩,⟨(R u71 Z1152 71),(R u60 (R u52 Z2662 52) 60),Z4125,(R u71 Z1152 71)⟩,⟨Z1525,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z1525,Z1525⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1616,Z3372,(R u6 (R u1 Z42 1) 6)⟩,⟨Z463,Z2016,Z3968,Z463⟩,⟨Z868,Z2371,Z4061,Z868⟩,⟨(R (R (R Z1318 u89 89) u92 92) u122 122),Z2771,Z4156,(R (R (R Z1318 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u6 Z256 6),Z1724,Z3446,(R u6 Z256 6)⟩,⟨Z610,Z2117,Z3999,Z610⟩,⟨Z951,(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z4090 u100 100),Z951⟩,⟨Z1428,Z2802,Z1428,Z1428⟩⟩,⟨⟨(R u71 Z308 71),(R u52 Z1811 52),Z3746,(R u71 Z308 71)⟩,⟨(R u70 Z673 70),(R (R Z2270 u100 100) u124 124),Z4024,(R u70 Z673 70)⟩,⟨(R u6 Z1067 6),(R (R (R Z2589 u113 113) u116 116) u122 122),(R Z4108 u100 100),(R u6 Z1067 6)⟩,⟨Z1510,Z2909,Z1510,Z1510⟩⟩,⟨⟨(R u1 Z373 1),(R u70 Z1941 70),Z3927,(R u1 Z373 1)⟩,⟨(R u71 Z732 71),Z2341,Z4042,(R u71 Z732 71)⟩,⟨Z1194,Z2700,Z4130,Z1194⟩,⟨(R u63 Z1538 63),(R (R Z3207 u122 122) u125 125),(R u63 Z1538 63),(R u63 Z1538 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1562,Z3306,(R (R u1 Z18 1) u5 5)⟩,⟨Z421,(R u70 Z1950 70),Z3943,Z421⟩,⟨Z777,Z2356,Z4049,Z777⟩,⟨Z1207,(R (R Z2747 u113 113) u125 125),Z4138,Z1207⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1636 u92 92),Z3380,(R u7 (R u1 Z89 1) 7)⟩,⟨Z512,Z2051,Z3981,Z512⟩,⟨Z882,Z2387,Z4067,Z882⟩,⟨(R (R Z1369 u89 89) u92 92),Z2783,(R (R Z1369 u89 89) u92 92),(R (R Z1369 u89 89) u92 92)⟩⟩,⟨⟨(R u70 Z279 70),(R Z1745 u100 100),Z3521,(R u70 Z279 70)⟩,⟨Z622,Z2154,Z4005,Z622⟩,⟨(R (R Z1002 u92 92) u116 116),Z2487,Z4095,(R (R Z1002 u92 92) u116 116)⟩,⟨(R (R Z1477 u89 89) u125 125),Z2836,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩⟩,⟨⟨(R u71 Z313 71),Z1886,Z3866,(R u71 Z313 71)⟩,⟨Z682,(R (R Z2297 u61 61) u173 173),Z4030,Z682⟩,⟨(R u70 Z1097 70),(R (R Z2643 u113 113) u116 116),Z4115,(R u70 Z1097 70)⟩,⟨Z1516,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z1516,Z1516⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1571,Z3317,(R u65 Z25 65)⟩,⟨Z450,(R u71 Z1988 71),Z3950,Z450⟩,⟨Z789,Z2362,Z4053,Z789⟩,⟨(R u57 Z1229 57),Z2753,Z4143,(R u57 Z1229 57)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u1 Z1656 1),Z3413,(R u71 (R u65 Z125 65) 71)⟩,⟨Z562,(R u57 Z2072 57),Z3986,Z562⟩,⟨Z896,(R u63 Z2399 63),Z4071,Z896⟩,⟨(R u60 (R u28 Z1385 28) 60),Z2790,(R u60 (R u28 Z1385 28) 60),(R u60 (R u28 Z1385 28) 60)⟩⟩,⟨⟨(R u7 Z287 7),Z1763,Z3633,(R u7 Z287 7)⟩,⟨(R u6 Z642 6),(R (R Z2168 u105 105) u122 122),Z4017,(R u6 Z642 6)⟩,⟨Z1039,(R u57 Z2502 57),Z4100,Z1039⟩,⟨Z1481,Z2859,Z1481,Z1481⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z1901 u69 69),Z3906,(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z700 7),(R (R Z2327 u105 105) u125 125),Z4035,(R u7 Z700 7)⟩,⟨(R u71 Z1139 71),(R u60 (R u52 Z2656 52) 60),Z4121,(R u71 Z1139 71)⟩,⟨Z1520,Z3158,Z1520,Z1520⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z1586 u127 127),Z3323,(R u6 (R u1 Z36 1) 6)⟩,⟨Z457,(R u71 Z2002 71),Z3963,Z457⟩,⟨(R u65 Z824 65),Z2367,Z4057,(R u65 Z824 65)⟩,⟨(R (R Z1294 u58 58) u154 154),Z2762,Z4149,(R (R Z1294 u58 58) u154 154)⟩⟩,⟨⟨(R Z189 u100 100),Z1693,Z3441,(R Z189 u100 100)⟩,⟨Z580,(R u57 Z2080 57),Z3993,Z580⟩,⟨Z929,Z2421,(R Z4078 u100 100),Z929⟩,⟨(R u60 (R u28 Z1393 28) 60),Z2794,(R u60 (R u28 Z1393 28) 60),(R u60 (R u28 Z1393 28) 60)⟩⟩,⟨⟨(R u71 Z301 71),Z1800,Z3670,(R u71 Z301 71)⟩,⟨(R u70 Z661 70),(R (R (R Z2195 u44 44) u59 59) u171 171),Z4021,(R u70 Z661 70)⟩,⟨(R Z1053 u69 69),(R u52 Z2554 52),(R Z4105 u100 100),(R Z1053 u69 69)⟩,⟨Z1500,(R Z2906 u116 116),Z1500,Z1500⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u6 Z1925 6),Z3917,(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z727 71),Z2332,Z4039,(R u71 Z727 71)⟩,⟨(R u71 Z1153 71),(R u60 (R u52 Z2664 52) 60),Z4126,(R u71 Z1153 71)⟩,⟨Z1526,Z3200,Z1526,Z1526⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1623,Z3373,(R u70 (R u65 Z62 65) 70)⟩,⟨Z466,Z2022,Z3969,Z466⟩,⟨Z873,Z2372,Z4063,Z873⟩,⟨(R (R (R Z1319 u89 89) u92 92) u122 122),Z2776,Z4158,(R (R (R Z1319 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u6 Z257 6),Z1725,Z3470,(R u6 Z257 6)⟩,⟨Z612,Z2124,Z4001,Z612⟩,⟨Z980,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4091,Z980⟩,⟨(R (R Z1450 u61 61) u157 157),(R u63 Z2820 63),(R (R Z1450 u61 61) u157 157),(R (R Z1450 u61 61) u157 157)⟩⟩,⟨⟨(R u71 Z309 71),(R (R Z1821 u44 44) u164 164),Z3756,(R u71 Z309 71)⟩,⟨(R u70 Z674 70),(R (R Z2273 u100 100) u124 124),Z4025,(R u70 Z674 70)⟩,⟨(R u6 Z1076 6),(R (R (R Z2591 u113 113) u116 116) u122 122),(R Z4109 u100 100),(R u6 Z1076 6)⟩,⟨Z1511,(R Z2910 u116 116),Z1511,Z1511⟩⟩,⟨⟨(R u1 Z377 1),(R u70 Z1944 70),Z3928,(R u1 Z377 1)⟩,⟨Z739,Z2343,Z4043,Z739⟩,⟨Z1196,Z2707,Z4132,Z1196⟩,⟨(R u63 Z1547 63),(R (R Z3209 u122 122) u125 125),(R u63 Z1547 63),(R u63 Z1547 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2437947 ok2437947)
